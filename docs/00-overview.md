# Overview & Architecture

A Lean 4 formalization scaffold of

> Michael D. Adams. **Towards the Essence of Hygiene.** POPL 2015.
> <https://doi.org/10.1145/2676726.2677013>

This document gives the high-level picture. See the companion files:

- [`01-definitions.md`](01-definitions.md) — every type and definition, file by file.
- [`02-theorems.md`](02-theorems.md) — lemmas and theorems, proved and open.
- [`03-paper-map.md`](03-paper-map.md) — section-by-section mapping and modeling choices.

## The thesis being formalized

The paper's central claim is that **hygiene = alpha equivalence + equivariance**:

- In the parts of a program already expanded into **k-syntax** (known binding
  structure), hygiene means each expansion step respects **alpha equivalence**. This is
  the *Reference Hygiene Criterion*.
- In the parts still **u-syntax** (unknown binding structure), we cannot use alpha
  equivalence, so hygiene is instead phrased as **equivariance** of macro transformers
  with respect to binder atoms. This is the *Binder Hygiene Criterion*.

Both notions come from **nominal logic** (Gabbay–Pitts): atoms, permutations, support,
equivariance. The technical enabler is that identifiers are **diatomic** — a pair
`<r b>` of a reference atom and a binder atom — rather than atomic symbols.

## Module dependency graph

```
                         Atoms
                           │
                        Syntax            (UStx, KStx, fresh)
                           │
                          Perm            (permutations, lifted action)
                           │
                         Subst            (Figure 6 capture redirection)
                           │
                         Alpha            (weakened α-equivalence, Figs 9–10)
                           │
                        Support           (support, equivariance, transformers)
                           │
                       Expansion          (small-step ⇝, Figure 5)
                           │
                        Hygiene           (the two criteria + hyg operator)
                           │
                        Examples          (the `or` macro)
```

Each module imports exactly its predecessor (a linear chain), so the build order matches
the conceptual order: atoms → syntax → permutations → substitution → alpha equivalence →
support/equivariance → expansion → hygiene → examples. `MacroHygiene.lean` is the root
that imports all of them.

## File-by-file summary

| File | Paper ref | Role |
|------|-----------|------|
| `Atoms.lean` | §4.6 | Reference atoms, binder atoms (disjoint sorts), diatomic identifiers `<r b>`, constants, reserved core-form atoms. |
| `Syntax.lean` | Fig. 2, §5.3 | `UStx` (u-syntax) and `KStx` (k-syntax) inductive types, the `fresh` form, atom-collection helpers. |
| `Perm.lean` | §5.1.1, Fig. 8 | `Perm`, transpositions `swap`, atom permutations `APerm`, the lifted action on identifiers / u-syntax / k-syntax / functions, and the functoriality lemmas. |
| `Subst.lean` | Fig. 6 | `subst b r` — replace the reference part of identifiers whose binder part is `b`. |
| `Alpha.lean` | Figs. 9–10 | `Alpha`, the weakened alpha equivalence on k-syntax; equivalence-relation packaging. |
| `Support.lean` | §5.1.2–5.1.3, 5.4 | `SupportsRef`/`SupportsBnd`, transformer outputs `FreshU`, `Transformer`, `BinderEquivariant`. |
| `Expansion.lean` | Fig. 5 | `MacroEnv`, the small-step `Step` relation, its reflexive-transitive closure `Steps`. |
| `Hygiene.lean` | §5.2, 5.4, 5.5 | `RefHygienic`, `BinderHygienic`, `Hygienic`; the `hyg` operator (Defs. 3 & 6); Theorems 5 & 7. |
| `Examples.lean` | §1, Fig. 3, §4.1 | The `or` transformer, an example environment, the introduced-binder example. |

## Build status

`lake build` succeeds (Lean 4.30.0, no mathlib). The development is self-contained:
every supporting lemma about permutations and substitution is proved; the five
*substantive* theorems of the paper are stated and left as `sorry` (see
[`02-theorems.md`](02-theorems.md)).

## What "scaffold" means here

The goal was to lay down the *definitions* and *theorem statements* faithfully so that the
hard proofs can be filled in incrementally. Concretely:

- All **datatypes** and **relations** are complete and typecheck.
- All **structural/functorial lemmas** (permutation identity, composition, inverse;
  `subst` computation rules) are **proved**.
- The **paper's named theorems** (equivariance of α, Theorems 5 and 7, the example) are
  **stated precisely** and marked `sorry`.
