import MacroHygiene.Hygiene

/-!
# Examples: the `or` macro

The running example of the paper (§1, Figure 3, §4.1, §5.3): a short-circuiting `or`
macro that expands `(or x . xs)` to `(let ([tmp x]) (if tmp tmp (or . xs)))`.

The transformer below is the hygienic version of §5.3: the `tmp` binder it introduces is
scoped by `fresh`, so the binder part `tmp.b` is locally declared rather than a global
gensym, and the transformer is equivariant with respect to binder atoms.
-/

namespace MacroHygiene

namespace Examples

/-- The atoms of the `tmp` identifier introduced by the `or` macro. -/
def tmpR : RefAtom := ⟨100⟩
def tmpB : BndAtom := ⟨100⟩

/-- The reference atom the `or` macro is bound to. -/
def orR : RefAtom := ⟨50⟩

/-- The transformer for `or` (Figure 3, in the hygienic style of §5.3):
* `(or)        ⇝ #f`
* `(or x)      ⇝ x`
* `(or x . xs) ⇝ fresh tmp.b. (let ([<tmp.r tmp.b> x]) (if tmp tmp (or . xs)))`

Note the head identifier of the input is reused for the recursive `(or . xs)` call, and
the introduced `tmp.b` is `fresh`-scoped. -/
def orTransformer : Transformer := fun stx =>
  match stx with
  | .pair _ .nil => ⟨[], .const (.bool false)⟩
  | .pair _ (.pair x .nil) => ⟨[], x⟩
  | .pair orId (.pair x xs) =>
      let tmp : UStx := .ident ⟨tmpR, tmpB⟩
      ⟨[tmpB],
        .list [.ident ⟨.letR, ⟨0⟩⟩,
               .list [.list [tmp, x]],
               .list [.ident ⟨.ifR, ⟨0⟩⟩, tmp, tmp, .pair orId xs]]⟩
  | s => ⟨[], s⟩

/-- A macro environment with just the `or` macro in scope. -/
def env : MacroEnv := fun r => if r = orR then some orTransformer else none

/-- The introduced-binder-hygiene example of §4.1.1:
`(let ([tmp #t]) (or #f tmp))` — the user's `tmp` must not be captured by the `tmp`
introduced by `or`. -/
def src : UStx :=
  .list [.ident ⟨.letR, ⟨1⟩⟩,
         .list [.list [.ident ⟨tmpR, tmpB⟩, .const (.bool true)]],
         .list [.ident ⟨orR, ⟨2⟩⟩, .const (.bool false), .ident ⟨tmpR, tmpB⟩]]

/-- The first expansion step exposes the outer `let`, freshly renaming its binding. -/
example : ∃ e', Step env (.ustx src) e' :=
  ⟨_, Step.letE (r' := ⟨200⟩) (by decide) (by decide)⟩

/-- Proof target: the hygienic `or` transformer satisfies the Binder Hygiene Criterion
(it introduces `tmp.b` only under `fresh`). -/
theorem orTransformer_binderEquivariant : BinderEquivariant orTransformer := by
  sorry

/-- Proof target: the example macro environment is hygienic with respect to binders. -/
theorem env_binderHygienic : BinderHygienic env := by
  intro r f hr
  unfold env at hr
  by_cases h : r = orR
  · simp [h] at hr
    exact hr ▸ orTransformer_binderEquivariant
  · simp [h] at hr

end Examples

end MacroHygiene
