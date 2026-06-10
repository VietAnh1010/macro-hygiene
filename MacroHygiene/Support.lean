import MacroHygiene.Alpha

/-!
# Support, equivariance, and macro transformers

§5.1.2 (support), §5.1.3 (equivariance), and §5.3–5.4 (fresh outputs and the
equivariance of transformers).

The support of an object is, intuitively, the set of atoms that "occur free" in it: a
finite set `s` *supports* `t` when every transposition of atoms outside `s` fixes `t` up
to alpha equivalence. A function is *equivariant* (w.r.t. a sort of atoms) when its
support (w.r.t. that sort) is empty — equivalently, when `π • f ≃ f` for every
permutation `π` of that sort, with `π • f = π ∘ f ∘ π⁻¹` interpreted extensionally.

Following §5.3, a macro transformer returns a `fresh`-wrapped syntax object: a finite set
of binder atoms scoped over a u-syntax body (`FreshU`). Its alpha equivalence is inherited
from the `fresh` form of k-syntax via `FreshU.toKStx`.
-/

namespace MacroHygiene

/-- `s` supports `t` with respect to reference atoms: transpositions of reference atoms
outside `s` fix `t` up to alpha (§5.1.2). `supp t` is the smallest such finite set; we
work with the supporting-set predicate to avoid choosing a canonical minimal set. -/
def SupportsRef (s : List RefAtom) (t : KStx) : Prop :=
  ∀ a b : RefAtom, a ∉ s → b ∉ s → Alpha ((APerm.swapR a b).permK t) t

/-- `s` supports `t` with respect to binder atoms (§5.1.2). -/
def SupportsBnd (s : List BndAtom) (t : KStx) : Prop :=
  ∀ a b : BndAtom, a ∉ s → b ∉ s → Alpha ((APerm.swapB a b).permK t) t

/-- The binder atoms occurring in a term support it: `suppᵇ t ⊆ KStx.bndAtoms t`. -/
theorem supportsBnd_bndAtoms (t : KStx) : SupportsBnd t.bndAtoms t := by
  sorry

/-- A `fresh`-wrapped u-syntax object: what a hygienic macro transformer returns (§5.3).
The binder atoms in `binders` are scoped over `body` and stand for the freshly generated
binder parts of identifiers introduced by the macro. -/
structure FreshU where
  binders : List BndAtom
  body : UStx
  deriving DecidableEq, Repr

namespace FreshU

/-- Embed a transformer output into k-syntax, with the body left unexpanded. -/
def toKStx (o : FreshU) : KStx := .fresh o.binders (.ustx o.body)

/-- Lifted permutation action. -/
def perm (π : APerm) (o : FreshU) : FreshU :=
  ⟨o.binders.map π.bnds, π.permU o.body⟩

@[simp] theorem toKStx_perm (π : APerm) (o : FreshU) :
    (o.perm π).toKStx = π.permK o.toKStx := rfl

end FreshU

/-- Alpha equivalence of transformer outputs, inherited from the `fresh` form. -/
def AlphaF (o o' : FreshU) : Prop := Alpha o.toKStx o'.toKStx

/-- A macro transformer: a function from the macro-invocation syntax object to the
`fresh`-wrapped syntax object it expands to (§3, §5.3). The paper allows transformers to
be arbitrary computable functions; here they are arbitrary Lean functions. -/
def Transformer : Type := UStx → FreshU

/-- A transformer is *equivariant with respect to binder atoms* when conjugating it with
any permutation `π` of binder atoms leaves it unchanged up to alpha:
`π ∘ f ∘ π⁻¹ ≃ f` extensionally (§5.1.3, §5.4). This is what lets the mathematics
distinguish a transformer that returns `<x.r x.b>` because it is the identity (equivariant)
from one that returns it as a constant (not equivariant: `x.b` is "introduced"). -/
def BinderEquivariant (f : Transformer) : Prop :=
  ∀ (π : Perm BndAtom) (s : UStx),
    AlphaF ((f ((APerm.ofBnd π.symm).permU s)).perm (APerm.ofBnd π)) (f s)

/-- `s` supports a function on u-syntax with respect to binder atoms: transpositions
outside `s` conjugate `f` to itself. Used to state Theorem 5, since computing the exact
support of a function is undecidable (§5.5). -/
def SupportsBndFn (s : List BndAtom) (f : UStx → UStx) : Prop :=
  ∀ a b : BndAtom, a ∉ s → b ∉ s →
    ∀ x : UStx, (APerm.swapB a b).permFn f x = f x

end MacroHygiene
