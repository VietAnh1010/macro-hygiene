# Lemmas & Theorems

Status of every proof obligation. **Proved** lemmas are the structural/functorial
infrastructure; **open** (`sorry`) ones are the paper's named results, left for
incremental filling.

---

## Proved (infrastructure)

### `Perm.lean`

| Lemma | Statement |
|-------|-----------|
| `Perm.swapFun_involutive` | `swapFun a b (swapFun a b x) = x` — transpositions are involutions. |
| `Perm.id_apply` | `Perm.id a = a`. |
| `Perm.swap_left` / `swap_right` | `swap a b a = b`, `swap a b b = a`. |
| `Perm.swap_not_mem` | `x ≠ a → x ≠ b → swap a b x = x`. |
| `APerm.id_refs_apply` / `id_bnds_apply` | identity atom-permutation acts trivially. |
| `APerm.comp_refs_apply` / `comp_bnds_apply` | composition computes componentwise. |
| `APerm.permIdent_id`, `permU_id`, `permK_id` | the identity permutation acts as the identity on identifiers / u-syntax / k-syntax. |
| `APerm.permU_comp`, `permK_comp` | the action is functorial: `(π∘ρ)•t = π•(ρ•t)`. |
| `APerm.permU_symm_permU`, `permU_permU_symm` | `π•(π⁻¹•s) = s` and `π⁻¹•(π•s) = s`. |

These establish that `permU`/`permK` are genuine (functorial, invertible) group actions —
the nominal-logic substrate everything else rests on.

### `Subst.lean`

| Lemma | Statement |
|-------|-----------|
| `subst_const`, `subst_nil`, `subst_pair` | computation rules (homomorphism). |
| `subst_ident_eq` | matching binder part ⇒ reference part redirected to `r`. |
| `subst_ident_ne` | non-matching binder part ⇒ identifier unchanged. |

### `Alpha.lean`

| Lemma | Statement |
|-------|-----------|
| `alpha_equivalence` | `Alpha` is an `Equivalence` (refl/symm/trans). |

### `Examples.lean`

| Result | Statement |
|--------|-----------|
| `example : ∃ e', Step env (.ustx src) e'` | the first expansion step of the §4.1.1 example fires (fresh-renaming the outer `let`). Confirms the `Step` relation is usable. |

---

## Open (the paper's theorems) — currently `sorry`

These are stated precisely; filling them is the substance of the formalization.

### 1. `Alpha.perm` — equivariance of alpha equivalence

```
theorem Alpha.perm {t u : KStx} (π : APerm) (h : Alpha t u) :
    Alpha (π.permK t) (π.permK u)
```

Standard nominal lemma: permutations preserve α-equivalence. Proof is by induction on the
`Alpha` derivation, using `permK_comp` to push permutations through the transpositions in
the binder rules. *Prerequisite for almost everything downstream.*

### 2. `supportsBnd_bndAtoms` — bndAtoms over-approximates support

```
theorem supportsBnd_bndAtoms (t : KStx) : SupportsBnd t.bndAtoms t
```

`KStx.bndAtoms t` is a finite supporting set w.r.t. binder atoms: a transposition of two
atoms both absent from `t` fixes `t` (here even on the nose, up to α). Justifies using
`bndAtoms` wherever the paper writes `suppᵇ`.

### 3. `hyg_binderEquivariant` — **Theorem 5** (Equivariance of Automated Hygiene)

```
theorem hyg_binderEquivariant (suppF : List BndAtom) (f : UStx → UStx)
    (hsupp : SupportsBndFn suppF f) : BinderEquivariant (hyg suppF f)
```

For any `f` with finite binder-support `suppF`, `hyg suppF f` is binder-equivariant — i.e.
wrapping a transformer in `hyg` makes it satisfy the Binder Hygiene Criterion. The paper's
proof: `hyg` `fresh`-captures exactly the binder atoms in the support, leaving empty
support.

### 4. `hyg_agrees_with_declarative` — **Theorem 7** (one direction)

```
theorem hyg_agrees_with_declarative (suppF : List BndAtom) (f : UStx → UStx)
    (hsupp : SupportsBndFn suppF f) (x : UStx)
    (hdisj : ∀ a ∈ suppF, a ∉ x.bndAtoms) :
    AlphaF (hyg suppF f x) ⟨suppF, f x⟩
```

The practical Definition 6 (`hyg`) agrees up to α with the declarative Definition 3
(`fresh (suppᵇ f) f`) applied via Fresh Application (Definition 4), in the disjoint case.
The paper's full Theorem 7 is the chain of equalities at the end of §5.5.

### 5. `Examples.orTransformer_binderEquivariant`

```
theorem orTransformer_binderEquivariant : BinderEquivariant orTransformer
```

The hygienic `or` macro is binder-equivariant (it introduces `tmp.b` only under `fresh`).
A concrete instance of Criterion 2; the natural first target once `Alpha.perm` is done.

---

## Proved corollary depending on an open lemma

```
theorem binderHygienic_of_hyg (Γ : MacroEnv)
    (h : ∀ r tf, Γ r = some tf → ∃ suppF f, SupportsBndFn suppF f ∧ tf = hyg suppF f) :
    BinderHygienic Γ
```

If every macro in `Γ` is a `hyg`-wrapped transformer, the system satisfies the Binder
Hygiene Criterion. The *proof here is complete* — it reduces to Theorem 5
(`hyg_binderEquivariant`), so it becomes unconditional once that `sorry` is discharged.

Likewise `Examples.env_binderHygienic` is fully proved modulo
`orTransformer_binderEquivariant`.

---

## Suggested proof order

1. `Alpha.perm` (unblocks the support and `hyg` theorems).
2. `supportsBnd_bndAtoms`.
3. `orTransformer_binderEquivariant` (concrete, good test of the machinery).
4. `hyg_binderEquivariant` (Theorem 5).
5. `hyg_agrees_with_declarative` (Theorem 7).
