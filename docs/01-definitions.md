# Definitions

Every type and definition in the development, in dependency order. Names are given in
their fully-qualified form under the `MacroHygiene` namespace.

---

## `Atoms.lean` — diatomic identifiers (§4.6)

The crux of the paper: identifiers carry two atoms from **disjoint** domains.

| Name | Kind | Meaning |
|------|------|---------|
| `RefAtom` | `structure` (`val : Nat`) | A **reference atom** `x.r` — what an identifier refers to in a reference position. |
| `BndAtom` | `structure` (`val : Nat`) | A **binder atom** `x.b` — determines what an identifier captures in a binding position. Disjoint from `RefAtom` by being a distinct type. |
| `Ident` | `structure` (`ref : RefAtom`, `bnd : BndAtom`) | A **diatomic identifier** `<r b>`. |
| `Const` | `inductive` (`bool Bool`, `num Nat`) | Constants `#f #t 1 2 …`. |

Reserved reference atoms for core forms (so freshly generated atoms never collide with
them, per Fig. 5): `RefAtom.lambdaR`, `ifR`, `letR`, `letrecR`, `letSyntaxR`,
`letrecSyntaxR`, `syntaxR`, collected in `coreRefAtoms : List RefAtom`.

All four datatypes derive `DecidableEq` and `Repr`.

---

## `Syntax.lean` — u-syntax and k-syntax (Fig. 2, §5.3)

### `UStx` — u-syntax (unknown binding structure)

```
inductive UStx
  | ident (i : Ident)
  | const (c : Const)
  | nil
  | pair (car cdr : UStx)
```

Plain s-expressions over identifiers and constants — exactly Figure 2's
`stx ::= i | c | () | (stx . stx)`.

Helpers:
- `UStx.list : List UStx → UStx` — encode a proper list as nested pairs.
- `UStx.refAtoms : UStx → List RefAtom` — reference atoms occurring in a term.
- `UStx.bndAtoms : UStx → List BndAtom` — binder atoms occurring in a term (this *is* the
  support w.r.t. binder atoms for u-syntax, whose α-equivalence is trivial).

### `KStx` — k-syntax (known binding structure)

```
inductive KStx
  | const (c : Const)
  | var (r : RefAtom)                              -- binding positions hold ref atoms
  | lam (param : RefAtom) (body : KStx)
  | app (fn arg : KStx)
  | ite (tst thn els : KStx)
  | letE / letrecE / letSyn / letrecSyn
        (x : RefAtom) (rhs body : KStx)
  | syn (s : UStx)                                 -- (syntax stx)
  | ustx (s : UStx)                                -- not-yet-expanded code
  | fresh (bs : List BndAtom) (body : KStx)        -- §5.3 scoping construct
```

Two points of fidelity to the paper:
- **Binding positions hold reference atoms** (`var`, the `RefAtom` fields), because in
  §4.6 variable references expand to their reference part.
- **`fresh`** brings a set of binder atoms into scope of a body; it is what a hygienic
  macro returns (§5.3).

Helpers: `KStx.refAtoms` and `KStx.bndAtoms` (the latter is a syntactic
over-approximation of the binder support, used to break a circularity in `Alpha`).

**Simplifications** (each mechanical to generalize): single binder per `lam`, single
argument per `app`, single binding per `let`-family, and `syntax-case`/patterns omitted
(transformers are modeled semantically — see `Support`/`Expansion`).

---

## `Perm.lean` — permutations (§5.1.1, Fig. 8)

### `Perm α` — an invertible total map

```
structure Perm (α) where
  toFun  : α → α
  invFun : α → α
  left_inv  : ∀ a, invFun (toFun a) = a
  right_inv : ∀ a, toFun (invFun a) = a
```

Operations: `Perm.id`, `Perm.symm` (`π⁻¹`), `Perm.comp`, the transposition
`Perm.swap a b` (`(a ↔ b)`) built on `swapFun`, and `Perm.swaps as bs` (the
`(a⃗ ↔ b⃗)` of the paper, a fold of transpositions). `CoeFun` lets a `Perm` be applied
like a function.

### `APerm` — an atom permutation

```
structure APerm where
  refs : Perm RefAtom
  bnds : Perm BndAtom
```

Because the two atom sorts are disjoint, a permutation of atoms is one permutation per
sort. Constructors: `APerm.id`, `symm`, `comp`, `ofRef`, `ofBnd` (acts only on binder
atoms — the kind quantified over in the Binder Hygiene Criterion), and the transpositions
`swapR`, `swapB`, `swapsB`, `swapsR`.

### The lifted action (Figure 8)

- `APerm.permIdent : APerm → Ident → Ident` — `π • <r b> = <π•r π•b>`.
- `APerm.permU : APerm → UStx → UStx` — homomorphism over u-syntax.
- `APerm.permK : APerm → KStx → KStx` — homomorphism over k-syntax; **applies to binding
  positions too** (else permutations would cause unintended capture).
- `APerm.permFn : APerm → (UStx → UStx) → (UStx → UStx)` — `π • f = π ∘ f ∘ π⁻¹`; inputs
  that flow to the output have `π` canceled by `π⁻¹`.

---

## `Subst.lean` — capture redirection (Fig. 6)

```
def subst (b : BndAtom) (r : RefAtom) : UStx → UStx
```

Replaces the reference part of every identifier whose binder part is `b` with `r`; a
homomorphism elsewhere. Used by the binding-form rules of `Step` to redirect exactly the
identifiers captured by a newly-exposed binder to a freshly generated reference atom.

---

## `Alpha.lean` — weakened alpha equivalence (Figs. 9–10)

```
inductive Alpha : KStx → KStx → Prop
```

The §5.2 alpha equivalence: it accounts for binding structure manifest in k-syntax but
admits **no** non-trivial equivalences in u-syntax (`ustx`/`syn` leaves get only
reflexivity). It is closed under reflexivity, symmetry, transitivity, and congruence.

- **Binder rules** (`lam`, `letE`, `letrecE`, `letSyn`, `letrecSyn`) follow Figure 9: each
  carries a finite avoidance list `L` and quantifies over fresh ref atoms `c ∉ L`,
  comparing bodies after the transposition `(x ↔ c)` / `(x' ↔ c)` — the standard
  "for all but finitely many" (`∀∞`) rendering. The `letrec` variants split the rhs and
  body hypotheses (a single `∧` of two `Alpha`s would be an illegal nested inductive).
- **`fresh` rules** (Figure 10): `fresh` with a renaming quantifier; `freshNil`
  (`fresh [] body ≃ body`); `freshDrop` (may add binder atoms not in the body — stated
  via `KStx.bndAtoms` to avoid the support/α circularity).
- **Congruence rules** for every constructor.

Packaged as `alpha_equivalence : Equivalence Alpha`.

---

## `Support.lean` — support, equivariance, transformers (§5.1.2–5.1.3, 5.4)

- `SupportsRef (s : List RefAtom) (t : KStx)` / `SupportsBnd (s : List BndAtom) (t)` —
  `s` supports `t` w.r.t. ref / binder atoms: transpositions of atoms outside `s` fix `t`
  up to α. (We use the supporting-set *predicate* rather than choosing a canonical minimal
  `supp t`.)
- `FreshU` — a `fresh`-wrapped u-syntax object `⟨binders, body⟩`: what a hygienic
  transformer returns (§5.3). `FreshU.toKStx` embeds it as `fresh binders (ustx body)`;
  `FreshU.perm` is its permutation action.
- `AlphaF (o o' : FreshU)` — α-equivalence of transformer outputs, inherited via
  `toKStx`.
- `Transformer := UStx → FreshU` — a macro transformer (arbitrary Lean function, matching
  the paper's "any Turing-computable function").
- `BinderEquivariant (f : Transformer)` — **Criterion 2's core**: conjugating `f` by any
  binder-atom permutation `π` leaves it unchanged up to α. This is what distinguishes an
  identity transformer (equivariant) from a constant one (not — the returned binder atom
  is "introduced").
- `SupportsBndFn (s) (f : UStx → UStx)` — `s` supports a *function* w.r.t. binder atoms;
  used to state Theorem 5 since a function's exact support is undecidable (§5.5).

---

## `Expansion.lean` — small-step expansion (Fig. 5)

- `MacroEnv := RefAtom → Option Transformer` — which ref atoms are bound to which
  transformers (a global map standing in for `let-syntax` scoping).
- `headSpecial Γ` — whether a compound form's head names a core form or in-scope macro;
  gates the function-application fallback.
- `Step Γ : KStx → KStx → Prop` — the relation `e ⇝ e'`. Redexes are `ustx` leaves;
  **congruence holds for k-syntax constructors only**, so expansion always proceeds at an
  outermost unexpanded expression. Key rules:
  - `const`, `var` — `⟨c⟩ ⇝ c`, `<r b> ⇝ r`.
  - `macroCall` — apply the in-scope transformer; output is `fresh`-wrapped (so introduced
    binder parts are locally scoped, §5.3).
  - `lam`/`letE`/`letrecE`/`letSyn`/`letrecSyn` — generate a fresh ref atom `r'` for the
    binding position and `subst b r'` the captured identifiers.
  - `ite`, `syn` — structural.
  - `appE` — function application fallback when the head is not special.
  - `cong…` — one congruence rule per k-syntax constructor field.
- `Steps Γ` — the reflexive-transitive closure `⇝*`.

---

## `Hygiene.lean` — the criteria and `hyg` (§5.2, 5.4, 5.5)

- `RefHygienic Γ` — **Criterion 1**: `e₁ ≃ e₂` and `e₁ ⇝ e₁'` imply some `e₂'` with
  `e₂ ⇝ e₂'` and `e₁' ≃ e₂'` (a one-step "diamond up to α").
- `BinderHygienic Γ` — **Criterion 2**: every transformer in `Γ` is `BinderEquivariant`.
- `Hygienic Γ := RefHygienic Γ ∧ BinderHygienic Γ`.
- `freshBndAtoms (avoid) (n)` — `n` binder atoms fresh for everything in `avoid`.
- `hyg (suppF : List BndAtom) (f : UStx → UStx) : Transformer` — **Definition 6**: rename
  the input's binder atoms away from `suppF` and the input (the permutation `π`), apply
  `π • f`, and `fresh`-wrap the output's binder atoms that did not come from the input.

See [`02-theorems.md`](02-theorems.md) for the theorems stated here.

---

## `Examples.lean` — the `or` macro (§1, Fig. 3, §4.1)

- `orTransformer : Transformer` — the hygienic `or` of Figure 3 / §5.3:
  `(or)⇝#f`, `(or x)⇝x`, `(or x . xs)⇝fresh tmp.b. (let ([<tmp.r tmp.b> x]) (if tmp tmp (or . xs)))`.
- `env : MacroEnv` — environment with just `or` in scope.
- `src : UStx` — the introduced-binder example `(let ([tmp #t]) (or #f tmp))` from §4.1.1.
- An `example` discharging the first expansion step (the outer `let` with a fresh
  binding) — this one is **proved**, demonstrating the `Step` relation runs.
