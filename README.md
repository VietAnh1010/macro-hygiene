# MacroHygiene

A Lean 4 formalization scaffold of

> Michael D. Adams. **Towards the Essence of Hygiene.** POPL 2015.
> <https://doi.org/10.1145/2676726.2677013>

The paper gives the first algorithm-independent, *mathematical* definition of macro
hygiene, recasting it as a combination of **alpha equivalence** (over the parts of the
program whose binding structure is known) and nominal-logic **equivariance** (over macro
transformers). This project sets up the language, the expansion relation, and the two
hygiene criteria so the central theorems can be filled in.

## Layout

| File | Paper | Contents |
|------|-------|----------|
| `MacroHygiene/Atoms.lean` | §4.6 | Reference atoms, binder atoms, **diatomic identifiers** `<r b>`, constants, reserved core-form atoms |
| `MacroHygiene/Syntax.lean` | Fig. 2, §5.3 | **U-syntax** (unknown binding structure) and **K-syntax** (known), plus the `fresh` form |
| `MacroHygiene/Perm.lean` | §5.1.1, Fig. 8 | Nominal **permutations**, transpositions `(a ↔ b)`, their lifted action on syntax and on functions (`π • f = π ∘ f ∘ π⁻¹`) |
| `MacroHygiene/Subst.lean` | Fig. 6 | The `subst` helper that redirects captured identifiers |
| `MacroHygiene/Alpha.lean` | Fig. 9, Fig. 10 | Weakened **alpha equivalence** for k-syntax and `fresh` |
| `MacroHygiene/Support.lean` | §5.1.2–5.1.3, §5.4 | **Support**, **equivariance**, transformer outputs (`FreshU`), binder-equivariance of transformers |
| `MacroHygiene/Expansion.lean` | Fig. 5 | Small-step **macro expansion** `⇝` with diatomic identifiers |
| `MacroHygiene/Hygiene.lean` | §5.2, §5.4, §5.5 | **Criterion 1 (Reference Hygiene)**, **Criterion 2 (Binder Hygiene)**, and the `hyg` operator (Defs. 3 & 6, Thms. 5 & 7) |
| `MacroHygiene/Examples.lean` | §1, Fig. 3, §4.1 | The running `or` macro and the introduced-binder-hygiene example |

## The two criteria

```text
RefHygienic Γ     -- every step respects alpha:  e₁ ≃ e₂, e₁ ⇝ e₁'  ⇒  ∃ e₂', e₂ ⇝ e₂', e₁' ≃ e₂'
BinderHygienic Γ  -- every transformer is equivariant w.r.t. binder atoms
Hygienic Γ        -- both of the above
```

## Open proof obligations

The scaffold compiles; the substantive theorems are stated and marked `sorry`:

- `Alpha.perm` — equivariance of alpha equivalence (standard nominal lemma).
- `supportsBnd_bndAtoms` — `KStx.bndAtoms` over-approximates the binder support.
- `hyg_binderEquivariant` — **Theorem 5**: `hyg` always yields an equivariant transformer.
- `hyg_agrees_with_declarative` — **Theorem 7**: Definition 6 agrees with Definition 3 up to alpha.
- `Examples.orTransformer_binderEquivariant` — the hygienic `or` macro is binder-equivariant.

## Building

```bash
lake build
```

Requires the Lean toolchain pinned in `lean-toolchain` (Lean 4.30.0). No external
dependencies — the development is self-contained (no mathlib).
