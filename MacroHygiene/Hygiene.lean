import MacroHygiene.Expansion

/-!
# The hygiene criteria and the `hyg` operator

The heart of the paper (§5.2, §5.4, §5.5): hygiene is the combination of

* **Criterion 1 (Reference Hygiene)** — each expansion step respects the (weakened)
  alpha equivalence over the already-exposed binding structure of k-syntax; and
* **Criterion 2 (Binder Hygiene)** — every macro transformer is equivariant with respect
  to binder atoms.

Criterion 2 also accounts for *observed-binder* hygiene (§5.6): an equivariant
transformer cannot observe the binder parts of its input except to compare them with
each other, since any function that branches on a specific binder atom has that atom in
its support.

`hyg` (Definitions 3 and 6) automates binder hygiene: it wraps a transformer's output in
`fresh` for every binder atom in the transformer's support, after renaming the input's
binder atoms out of the way. Theorem 5 states that the result is always equivariant;
Theorem 7 states that the practical version (Definition 6, implemented here) agrees with
the declarative one (Definition 3) up to alpha.
-/

namespace MacroHygiene

/-! ## The two hygiene criteria -/

/-- **Criterion 1 (Reference Hygiene).** A macro expansion system is hygienic with regard
to references iff every expansion step respects alpha equivalence: whenever `e₁ ≃ e₂` and
`e₁ ⇝ e₁'`, there exists `e₂'` with `e₂ ⇝ e₂'` and `e₁' ≃ e₂'`. -/
def RefHygienic (Γ : MacroEnv) : Prop :=
  ∀ ⦃e₁ e₂ e₁' : KStx⦄, Alpha e₁ e₂ → Step Γ e₁ e₁' →
    ∃ e₂', Step Γ e₂ e₂' ∧ Alpha e₁' e₂'

/-- **Criterion 2 (Binder Hygiene).** A macro system is hygienic with respect to binders
iff all its transformers are equivariant with respect to binder atoms. -/
def BinderHygienic (Γ : MacroEnv) : Prop :=
  ∀ (r : RefAtom) (f : Transformer), Γ r = some f → BinderEquivariant f

/-- A macro system is hygienic iff it satisfies both criteria (§5.7). -/
def Hygienic (Γ : MacroEnv) : Prop :=
  RefHygienic Γ ∧ BinderHygienic Γ

/-! ## Automating hygiene: the `hyg` operator -/

/-- `n` binder atoms fresh for everything in `avoid`. -/
def freshBndAtoms (avoid : List BndAtom) (n : Nat) : List BndAtom :=
  let m := (avoid.map BndAtom.val).foldr max 0
  (List.range n).map fun k => ⟨m + k + 1⟩

/-- **Definition 6 (Automated Hygiene, practical version).**

Given a finite over-approximation `suppF` of the transformer's support w.r.t. binder
atoms, `(hyg suppF f) x` first renames the binder atoms of `x` away from `suppF` and `x`
itself (the permutation `π` of Definition 6 — this is the analogue of `syntax-case`'s
mark/anti-mark dance, §6), applies `π • f`, and wraps the result in `fresh` for every
binder atom of the output that did not come from the input. -/
def hyg (suppF : List BndAtom) (f : UStx → UStx) : Transformer := fun x =>
  let sx := x.bndAtoms.eraseDups
  let tgt := freshBndAtoms (suppF ++ sx) sx.length
  let π : APerm := .ofBnd (Perm.swaps sx tgt)
  let out := π.permFn f x
  ⟨out.bndAtoms.eraseDups.filter (fun a => !sx.contains a), out⟩

/-- **Theorem 5 (Equivariance of Automated Hygiene).** For any `f` with a finite support
`suppF` with respect to binder atoms, `hyg suppF f` is equivariant with respect to binder
atoms — i.e. it satisfies the Binder Hygiene Criterion. -/
theorem hyg_binderEquivariant (suppF : List BndAtom) (f : UStx → UStx)
    (hsupp : SupportsBndFn suppF f) : BinderEquivariant (hyg suppF f) := by
  sorry

/-- **Theorem 7 (Equivalence of Automated Hygiene Definitions), one direction.**
When the support of the transformer is disjoint from the input's binder atoms,
Definition 6 (our `hyg`) agrees up to alpha with Definition 3 applied via fresh
application (Definition 4): `(fresh (suppᵇ f) f) x = (fresh (suppᵇ f) (f x))`. -/
theorem hyg_agrees_with_declarative (suppF : List BndAtom) (f : UStx → UStx)
    (hsupp : SupportsBndFn suppF f) (x : UStx)
    (hdisj : ∀ a ∈ suppF, a ∉ x.bndAtoms) :
    AlphaF (hyg suppF f x) ⟨suppF, f x⟩ := by
  sorry

/-- A system whose every macro is wrapped in `hyg` satisfies the Binder Hygiene
Criterion (immediate from Theorem 5). -/
theorem binderHygienic_of_hyg (Γ : MacroEnv)
    (h : ∀ r tf, Γ r = some tf →
      ∃ suppF f, SupportsBndFn suppF f ∧ tf = hyg suppF f) :
    BinderHygienic Γ := by
  intro r tf hr
  obtain ⟨suppF, f, hsupp, rfl⟩ := h r tf hr
  exact hyg_binderEquivariant suppF f hsupp

end MacroHygiene
