# Paper → Formalization Map

Where each construct of Adams (2015) lives in the code, and the deliberate modeling
choices and simplifications made.

## Section / figure index

| Paper | Construct | Lean |
|-------|-----------|------|
| §2 | Diatomic identifiers `<r b>` | `Ident` (`Atoms.lean`) |
| §3, Fig. 1 | Compilation pipeline (read → inject → expand → compile) | modeled only as the expansion fragment (`Step`) |
| Fig. 2 | U-syntax grammar | `UStx` (`Syntax.lean`) |
| Fig. 2 | K-syntax grammar | `KStx` (`Syntax.lean`) |
| Fig. 2 | Patterns | omitted (see below) |
| Fig. 3 | The `or` macro definition | `orTransformer` (`Examples.lean`) |
| Fig. 4 | Naive (non-hygienic) expansion | not modeled (illustrative only) |
| §4.1.1 | Introduced-binder violation example | `src` (`Examples.lean`) |
| §4.6 | Splitting identifiers into ref/binder parts | `RefAtom`, `BndAtom`, `Ident` |
| Fig. 5 | Macro expansion with diatomic identifiers | `Step` (`Expansion.lean`) |
| Fig. 6 | `subst` | `subst` (`Subst.lean`) |
| Fig. 7 | Example hygienic expansion | not modeled (illustrative only) |
| §5.1.1, Fig. 8 | Permutations + lifted action | `Perm`, `APerm`, `permU`/`permK`/`permFn` |
| §5.1.2 | Support | `SupportsRef`, `SupportsBnd` (`Support.lean`) |
| §5.1.3 | Equivariance | `BinderEquivariant`, `SupportsBndFn` |
| §5.2, Fig. 9 | Weakened α-equivalence for k-syntax | `Alpha` (`Alpha.lean`) |
| §5.2 | **Criterion 1 (Reference Hygiene)** | `RefHygienic` (`Hygiene.lean`) |
| §5.3, Fig. 10 | `fresh` form + its expansion/perm/α | `KStx.fresh`, `Alpha` fresh rules, `FreshU` |
| §5.4 | **Criterion 2 (Binder Hygiene)** | `BinderHygienic` |
| §5.5, Def. 3 | Automated hygiene (declarative) | referenced in `hyg_agrees_with_declarative` |
| §5.5, Def. 4 | Fresh application | the RHS `⟨suppF, f x⟩` of Theorem 7 |
| §5.5, Def. 6 | Automated hygiene (practical) | `hyg` (`Hygiene.lean`) |
| §5.5, Thm. 5 | Equivariance of `hyg` | `hyg_binderEquivariant` |
| §5.5, Thm. 7 | Def. 3 = Def. 6 up to α | `hyg_agrees_with_declarative` |
| §5.6 | Observed-binder hygiene | subsumed by `BinderEquivariant` (see below) |
| §6 | Correspondence to `syntax-case` | discussed in `hyg` docstring; not formalized |

## Modeling choices

### Disjoint atom sorts as distinct types
The paper stresses reference and binder atoms are "from mutually disjoint domains."
Rather than tag a single atom type, `RefAtom` and `BndAtom` are **separate structures**, so
a binder atom literally cannot appear in a reference position. An `APerm` is correspondingly
a pair of permutations, one per sort, which makes "equivariance *with respect to binder
atoms*" the clean statement `APerm.ofBnd π` (reference part = identity).

### Transformers are semantic functions
Figure 2's `syntax-case`/`syntax`/pattern language is **omitted**. The paper treats macro
transformers as arbitrary computable functions (§5.2: "macro transformers can be any
Turing computable function"), so we model a `Transformer` directly as a Lean function
`UStx → FreshU`. This is exactly the level at which Criteria 1–2 and `hyg` are stated, so
nothing about hygiene is lost; only the surface syntax for *writing* macros is elided.

### `fresh`-wrapped outputs instead of global gensym
Per §5.3, a hygienic transformer returns `(fresh (b⃗) body)` rather than calling a global
`gensym`. `FreshU` captures this, and the freshness of introduced binder parts is handled
by the **α-equivalence of `fresh`** (Fig. 10) rather than by a side-effecting counter. This
is what makes the Binder Hygiene Criterion a purely equational condition.

### Observed-binder hygiene comes for free
§5.6's third, less-discussed form of hygiene (a transformer must not *observe* input binder
atoms except by comparison) is **not a separate definition** here. As the paper notes, it
is exactly what equivariance already rules out: a transformer that branches on a specific
binder atom has that atom in its support and so fails `BinderEquivariant`. So `Criterion 2`
captures it automatically.

### Support as a predicate, not a function
The paper writes `supp t` for the *smallest* finite supporting set. Defining that requires
choosing a canonical minimum; we instead use the supporting-*set predicate*
`SupportsRef`/`SupportsBnd` and, where the paper writes `suppᵇ`, the concrete
over-approximation `KStx.bndAtoms`. `supportsBnd_bndAtoms` is the bridge lemma. This avoids
a chicken-and-egg between `supp` (defined via α) and the `freshDrop` α-rule (which mentions
`supp`).

### Single-binder / single-argument forms
Figure 2 uses vector notation `(lambda (i⃗) ast⃗)`. We restrict to one binder, one body,
one application argument, one `let` binding. The paper itself says it "gloss[es] over which
repetitions are zero-or-more versus one-or-more"; generalizing to lists is mechanical and
orthogonal to hygiene.

### Global `MacroEnv` instead of threaded scoping
`let-syntax`/`letrec-syntax` scoping of transformers is approximated by a global
`MacroEnv : RefAtom → Option Transformer`, matching the paper's informal "currently
in-scope transformer." The `letSyn`/`letrecSyn` forms still expand structurally.

### Freshness is redex-local
Fig. 5's `r⃗'` are "fresh reference atoms" (globally). The `Step` rules require freshness
only relative to the redex (`r' ∉ refAtoms`). The global guarantee is recovered through
Criterion 1, which is stated **up to α**, so the particular choice of fresh atom is
immaterial.

## Not modeled

- The reader / injection / compile stages of Figure 1 (only expansion matters for hygiene).
- The hygiene-"bending" operators `datum->syntax`, `syntax->datum`, `quote` (§6).
- The `syntax-case` algorithm correspondence (§6) — discussed informally in code comments.
- Naive (non-hygienic) expansion (Figs. 4, 7 are illustrative).
