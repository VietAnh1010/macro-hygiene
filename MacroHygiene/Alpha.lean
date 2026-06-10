import MacroHygiene.Subst

/-!
# Alpha equivalence for k-syntax

Figure 9 (alpha equivalence for k-syntax) and Figure 10 (alpha equivalence for `fresh`).

This is the weakened alpha equivalence of §5.2: it accounts for the binding structure
manifest in k-syntax but assumes **no** non-trivial equivalences in u-syntax (whose
binding structure is unknown), other than reflexivity. It is a conservative approximation
of whatever the actual binding structure may be, and is exactly what the Reference
Hygiene Criterion is stated against.

The paper's `∀∞ i''` ("for all but finitely many") quantifier is rendered in the standard
way: each binder rule carries a finite avoidance list `L` and quantifies over all fresh
atoms outside `L`.

One deviation from Figure 10: the weakening rule for `fresh` allows adding atoms `bs₀`
with `bs₀ ∩ supp body = ∅`; since `supp` is itself defined in terms of alpha equivalence,
we break the circularity by using the syntactic over-approximation `KStx.bndAtoms` in
place of the support.
-/

namespace MacroHygiene

open APerm

/-- Alpha equivalence on k-syntax (Figures 9 and 10). Closed under reflexivity, symmetry,
transitivity, and congruence; u-syntax leaves (`ustx`, `syn`) admit only reflexivity. -/
inductive Alpha : KStx → KStx → Prop where
  | refl (t : KStx) : Alpha t t
  | symm {t u : KStx} : Alpha t u → Alpha u t
  | trans {t u v : KStx} : Alpha t u → Alpha u v → Alpha t v
  -- binder rules (Figure 9)
  | lam {x x' : RefAtom} {body body' : KStx} (L : List RefAtom)
      (h : ∀ c, c ∉ L →
        Alpha ((swapR x c).permK body) ((swapR x' c).permK body')) :
      Alpha (.lam x body) (.lam x' body')
  | letE {x x' : RefAtom} {rhs rhs' body body' : KStx} (L : List RefAtom)
      (hrhs : Alpha rhs rhs')
      (hbody : ∀ c, c ∉ L →
        Alpha ((swapR x c).permK body) ((swapR x' c).permK body')) :
      Alpha (.letE x rhs body) (.letE x' rhs' body')
  | letrecE {x x' : RefAtom} {rhs rhs' body body' : KStx} (L : List RefAtom)
      (hrhs : ∀ c, c ∉ L →
        Alpha ((swapR x c).permK rhs) ((swapR x' c).permK rhs'))
      (hbody : ∀ c, c ∉ L →
        Alpha ((swapR x c).permK body) ((swapR x' c).permK body')) :
      Alpha (.letrecE x rhs body) (.letrecE x' rhs' body')
  | letSyn {x x' : RefAtom} {rhs rhs' body body' : KStx} (L : List RefAtom)
      (hrhs : Alpha rhs rhs')
      (hbody : ∀ c, c ∉ L →
        Alpha ((swapR x c).permK body) ((swapR x' c).permK body')) :
      Alpha (.letSyn x rhs body) (.letSyn x' rhs' body')
  | letrecSyn {x x' : RefAtom} {rhs rhs' body body' : KStx} (L : List RefAtom)
      (hrhs : ∀ c, c ∉ L →
        Alpha ((swapR x c).permK rhs) ((swapR x' c).permK rhs'))
      (hbody : ∀ c, c ∉ L →
        Alpha ((swapR x c).permK body) ((swapR x' c).permK body')) :
      Alpha (.letrecSyn x rhs body) (.letrecSyn x' rhs' body')
  -- fresh rules (Figure 10)
  | fresh {bs bs' : List BndAtom} {body body' : KStx} (L : List BndAtom)
      (hlen : bs.length = bs'.length)
      (h : ∀ cs : List BndAtom, cs.length = bs.length → cs.Nodup →
        (∀ c ∈ cs, c ∉ L) →
        Alpha ((swapsB bs cs).permK body) ((swapsB bs' cs).permK body')) :
      Alpha (.fresh bs body) (.fresh bs' body')
  | freshNil {body : KStx} : Alpha (.fresh [] body) body
  | freshDrop {bs bs₀ : List BndAtom} {body : KStx}
      (h : ∀ b ∈ bs₀, b ∉ body.bndAtoms) :
      Alpha (.fresh bs body) (.fresh (bs ++ bs₀) body)
  -- congruence rules
  | congLam {x : RefAtom} {body body' : KStx} :
      Alpha body body' → Alpha (.lam x body) (.lam x body')
  | congApp {fn fn' arg arg' : KStx} :
      Alpha fn fn' → Alpha arg arg' → Alpha (.app fn arg) (.app fn' arg')
  | congIte {t t' c c' a a' : KStx} :
      Alpha t t' → Alpha c c' → Alpha a a' → Alpha (.ite t c a) (.ite t' c' a')
  | congLetE {x : RefAtom} {rhs rhs' body body' : KStx} :
      Alpha rhs rhs' → Alpha body body' → Alpha (.letE x rhs body) (.letE x rhs' body')
  | congLetrecE {x : RefAtom} {rhs rhs' body body' : KStx} :
      Alpha rhs rhs' → Alpha body body' →
      Alpha (.letrecE x rhs body) (.letrecE x rhs' body')
  | congLetSyn {x : RefAtom} {rhs rhs' body body' : KStx} :
      Alpha rhs rhs' → Alpha body body' → Alpha (.letSyn x rhs body) (.letSyn x rhs' body')
  | congLetrecSyn {x : RefAtom} {rhs rhs' body body' : KStx} :
      Alpha rhs rhs' → Alpha body body' →
      Alpha (.letrecSyn x rhs body) (.letrecSyn x rhs' body')
  | congFresh {bs : List BndAtom} {body body' : KStx} :
      Alpha body body' → Alpha (.fresh bs body) (.fresh bs body')

/-- `Alpha` is an equivalence relation. -/
theorem alpha_equivalence : Equivalence Alpha :=
  ⟨Alpha.refl, Alpha.symm, Alpha.trans⟩

/-- Alpha equivalence is equivariant: permutations of atoms preserve it. (Standard
nominal-logic fact; used implicitly throughout §5.) -/
theorem Alpha.perm {t u : KStx} (π : APerm) (h : Alpha t u) :
    Alpha (π.permK t) (π.permK u) := by
  sorry

end MacroHygiene
