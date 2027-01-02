use oxc_allocator::{Allocator, ArenaVec, BitSet, TakeIn};
use oxc_ast::ast::*;
use oxc_semantic::{Scoping, SymbolId};
use oxc_syntax::scope::ScopeId;

use crate::{TraverseCtx, symbol_state::SymbolState};

/// Decides which function bodies a pass has to visit. All sets contain scopes of functions, or the
/// root. See `docs/CORRECTNESS.md` for the rules.
pub struct Revisit<'a> {
    /// The functions that the next pass has to visit.
    next: BitSet<'a>,
    /// Whether the next pass has to visit everything.
    next_is_full: bool,
    /// The functions that this pass visits: `next` of the previous pass, and the way to them.
    visited: BitSet<'a>,
    /// Whether this pass visits everything.
    is_full: bool,
    /// The functions skipped by this pass.
    skipped_scopes: BitSet<'a>,
    has_skips: bool,
    /// The statements of the body being skipped.
    pub(crate) skipped: Option<ArenaVec<'a, Statement<'a>>>,
    /// The functions whose body will move to another function in the next pass, or that got the body
    /// of another one in this pass. The next pass can still remove some of their variables.
    moving: BitSet<'a>,
    /// The functions that changed since `reuse_variables` last looked at them.
    changed_since_reuse: BitSet<'a>,
}

impl<'a> Revisit<'a> {
    pub(crate) fn new(scoping: &Scoping, allocator: &'a Allocator) -> Self {
        let bits = || BitSet::new_in(scoping.scopes_len(), allocator);
        let mut functions = bits();
        for scope in scoping.scope_descendants_from_root() {
            if scoping.scope_flags(scope).is_function() {
                functions.set_bit(scope.index());
            }
        }
        Self {
            next: bits(),
            next_is_full: false,
            visited: bits(),
            is_full: true,
            skipped_scopes: bits(),
            has_skips: false,
            skipped: None,
            moving: bits(),
            changed_since_reuse: functions,
        }
    }

    pub(crate) fn begin_pass(&mut self) {
        self.next.clear();
        self.moving.clear();
        self.skipped_scopes.clear();
        self.has_skips = false;
    }

    /// Visit the function again in the next pass.
    pub(crate) fn revisit(&mut self, function: ScopeId) {
        // The sets have no room for functions that were created since.
        if function.index() < self.next.capacity() {
            self.next.set_bit(function.index());
        } else {
            self.next_is_full = true;
        }
    }

    /// Visit the function that contains `scope` again in the next pass, and look for variables to
    /// reuse in it.
    pub(crate) fn revisit_function_around(&mut self, scope: ScopeId, scoping: &Scoping) {
        let function = function_around(scoping, scope);
        self.revisit(function);
        self.mark_changed(function);
    }

    /// The function got the variables of another one.
    pub(crate) fn receive_body(&mut self, function: ScopeId) {
        self.postpone_reuse(function);
        self.mark_changed(function);
    }

    /// Wait for the next pass before reusing the variables of the function.
    pub(crate) fn postpone_reuse(&mut self, function: ScopeId) {
        if function.index() < self.moving.capacity() {
            self.moving.set_bit(function.index());
        }
    }

    pub(crate) fn mark_changed(&mut self, function: ScopeId) {
        if function.index() < self.changed_since_reuse.capacity() {
            self.changed_since_reuse.set_bit(function.index());
        }
    }

    /// The functions in which variables could be reused that couldn't before, in order.
    pub(crate) fn take_changed_since_reuse(
        &mut self,
        scoping: &Scoping,
        symbols: &SymbolState<'_>,
    ) -> Vec<ScopeId> {
        // A variable that lost a reference may be needed for less long, or not captured anymore.
        for index in symbols.less_used.ones() {
            let scope_id = scoping.symbol_scope_id(SymbolId::from_usize(index));
            self.mark_changed(function_around(scoping, scope_id));
        }
        // The program is not a function, so its variables are never reused.
        self.changed_since_reuse.unset_bit(scoping.root_scope_id().index());
        let functions: Vec<_> = self
            .changed_since_reuse
            .ones()
            .filter(|&function| !self.moving.has_bit(function))
            .map(ScopeId::from_usize)
            .collect();
        for function in &functions {
            self.changed_since_reuse.unset_bit(function.index());
        }
        functions
    }

    /// Add the functions that depend on what this pass learned about symbols, and return whether
    /// another pass is needed.
    pub(crate) fn finish_pass(
        &mut self,
        scoping: &Scoping,
        symbols: &SymbolState<'_>,
        revisit_everything: bool,
    ) -> bool {
        // Only calls depend on what is known about a function.
        for index in symbols.summarized_functions.ones() {
            self.revisit_references(SymbolId::from_usize(index), scoping, |_, _| true);
        }
        // The declaration can depend on every reference: a function with fewer calls can be inlined.
        for index in symbols.less_used.ones() {
            let scope_id = scoping.symbol_scope_id(SymbolId::from_usize(index));
            self.revisit(function_around(scoping, scope_id));
        }
        for index in symbols.symbols_to_revisit.ones() {
            self.revisit_references(SymbolId::from_usize(index), scoping, |_, _| true);
        }
        for &(symbol_id, has_earlier_reads) in &symbols.better_known {
            self.revisit_references(symbol_id, scoping, |this, function| {
                has_earlier_reads || this.is_skipped(function, scoping)
            });
        }
        self.is_full = std::mem::take(&mut self.next_is_full) || revisit_everything;
        if self.is_full {
            return true;
        }
        if self.next.is_empty() {
            return false;
        }
        for &symbol_id in &symbols.collected_objects {
            self.revisit_references(symbol_id, scoping, |_, _| true);
        }
        self.visited.clear();
        for index in self.next.ones() {
            for scope in scoping.scope_ancestors(ScopeId::from_usize(index)) {
                if scope.index() < self.visited.capacity() {
                    if self.visited.has_bit(scope.index()) {
                        break;
                    }
                    self.visited.set_bit(scope.index());
                }
            }
        }
        true
    }

    fn revisit_references(
        &mut self,
        symbol_id: SymbolId,
        scoping: &Scoping,
        filter: impl Fn(&Self, ScopeId) -> bool,
    ) {
        for reference in scoping.get_resolved_references(symbol_id) {
            let function = function_around(scoping, reference.scope_id());
            if filter(self, function) {
                self.revisit(function);
            }
        }
    }

    /// Whether this pass skipped the function that contains `scope`.
    fn is_skipped(&self, scope: ScopeId, scoping: &Scoping) -> bool {
        self.has_skips
            && scoping
                .scope_ancestors(scope)
                .any(|scope| self.skipped_scopes.contains(scope.index()))
    }
}

/// The innermost function that contains `scope`, or the root.
fn function_around(scoping: &Scoping, scope: ScopeId) -> ScopeId {
    let mut scopes = scoping.scope_ancestors(scope);
    scopes
        .find(|&scope| scoping.scope_flags(scope).is_function())
        .unwrap_or_else(|| scoping.root_scope_id())
}

pub fn has_seen_reference(ctx: &TraverseCtx<'_>, symbol: SymbolId) -> bool {
    let revisit = &ctx.state.revisit;
    ctx.state.symbols.seen_references.has_bit(symbol.index())
        || (revisit.has_skips
            && ctx
                .scoping()
                .get_resolved_references(symbol)
                .any(|reference| revisit.is_skipped(reference.scope_id(), ctx.scoping())))
}

pub fn skip_settled_body<'a>(body: &mut FunctionBody<'a>, ctx: &mut TraverseCtx<'a>) -> bool {
    let revisit = &ctx.state.revisit;
    let scope = ctx.current_scope_id();
    if revisit.is_full
        || scope.index() >= revisit.visited.capacity()
        || revisit.visited.has_bit(scope.index())
        || ctx.is_tree_shake_only()
        || ctx.state.private_member_usage.is_in_declaring_class()
    {
        return false;
    }
    ctx.state.revisit.skipped_scopes.set_bit(scope.index());
    ctx.state.revisit.has_skips = true;
    ctx.state.revisit.skipped = Some(body.statements.take_in(ctx));
    true
}

#[cfg(test)]
mod tests {
    use oxc_allocator::Allocator;
    use oxc_ast::ast::Program;
    use oxc_parser::Source;
    use oxc_semantic::{Scoping, SemanticBuilder};
    use oxc_span::SourceType;
    use oxc_str::Ident;
    use oxc_syntax::reference::ReferenceFlags;

    use crate::{
        CompressOptions, ReusableTraverseCtx, compression_pass,
        peephole::{Normalize, NormalizeOptions},
        state::{CompressionMode, MinifierState},
    };

    fn parse<'a>(source_text: &'a str, allocator: &'a Allocator) -> (Program<'a>, Scoping) {
        let program = Source::from_str(source_text, SourceType::mjs(), allocator).parse().program;
        let scoping = SemanticBuilder::new().build(&program).semantic.into_scoping();
        (program, scoping)
    }

    /// The number of functions that `reuse_variables` analyzes again after the first pass, if the
    /// second one changes nothing.
    fn functions_to_analyze_again(source_text: &str) -> usize {
        let allocator = Allocator::default();
        let (mut program, scoping) = parse(source_text, &allocator);
        let options = CompressOptions::smallest();
        let state =
            MinifierState::new(&program, options, CompressionMode::Full, &scoping, &allocator);
        let mut ctx = ReusableTraverseCtx::new(state, scoping, &allocator);
        let options = NormalizeOptions {
            convert_while_to_fors: true,
            convert_const_to_let: true,
            remove_unnecessary_use_strict: true,
        };
        Normalize::new(options).build(&mut program, &mut ctx);
        compression_pass::finish_normalize_pass(&program, ctx.get_mut());
        let outcome = compression_pass::run_peephole_pass(&mut program, &mut ctx, true);
        assert!(outcome.removed_variables, "{source_text}");
        let ctx = ctx.get_mut();
        // The next pass starts with this.
        ctx.state.symbols.reset_values();
        ctx.state.revisit.take_changed_since_reuse(ctx.scoping.scoping(), &ctx.state.symbols).len()
    }

    #[test]
    fn analyze_again_after_a_merge_that_can_gain() {
        let merge = "export function f() { let a = g(); use(a, a); let b = h(); use(b, b) }";
        assert_eq!(functions_to_analyze_again(merge), 0);
        // It removes an assignment.
        let source = "export function k(a) { use(a); let c = g(); a = h(); return [c, c] }";
        assert_eq!(functions_to_analyze_again(source), 1);
        // The initializer of `c` is never read.
        let source = "export function k(a) { let b = g(a); use(b, b); let c = 0; try { c = h() } catch { c = 1 } return [c, c] }";
        assert_eq!(functions_to_analyze_again(source), 1);
        // It removes the copy to `x`.
        let source = "export function k(p) { let b = g(p); let x = b; let a = b; use(x, a); use(x, a); b = h(); return [b, b] }";
        assert_eq!(functions_to_analyze_again(source), 1);
        // One analysis doesn't see all variables.
        let declarations = (0..140).map(|i| format!("let v{i} = g(); use(v{i}, v{i});"));
        let source = format!("export function k() {{ {} }}", declarations.collect::<String>());
        assert_eq!(functions_to_analyze_again(&source), 1);
        assert_eq!(functions_to_analyze_again(&format!("{merge} {source}")), 1);
    }

    #[test]
    fn leave_the_program_out() {
        let allocator = Allocator::default();
        let (program, scoping) = parse("let a = 1; export function f() { return a }", &allocator);
        let options = CompressOptions::smallest();
        let mut state =
            MinifierState::new(&program, options, CompressionMode::Full, &scoping, &allocator);
        assert_eq!(state.revisit.take_changed_since_reuse(&scoping, &state.symbols).len(), 1);
        // `a` loses a reference, and it is a variable of the program.
        let a = scoping.get_root_binding(Ident::from("a")).unwrap();
        state.symbols.forget_reference(a, ReferenceFlags::Read);
        assert_eq!(state.revisit.take_changed_since_reuse(&scoping, &state.symbols).len(), 0);
    }
}
