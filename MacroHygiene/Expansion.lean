import MacroHygiene.Support

/-!
# The macro expansion relation

Figure 5: small-step macro expansion `⇝` with diatomic identifiers, closed under
congruence for k-syntax but *not* u-syntax (so expansion always proceeds at an outermost
unexpanded expression).

The key moves, following §4.6–§4.8 and §5.3:
* a variable reference `<r b>` expands to its reference part `r`;
* a binding form generates a fresh reference atom `r'` for its binding position and uses
  `subst b r'` to redirect exactly the identifiers whose binder part matches the bound
  identifier's binder part — these are the identifiers it captures;
* a macro call applies the in-scope transformer; the transformer returns a
  `fresh`-wrapped syntax object (§5.3), so the freshness of introduced binder parts is
  handled by the alpha equivalence of `fresh` rather than by a global gensym.

Simplifications:
* The transformer environment `MacroEnv` is a global map from reference atoms to
  transformers rather than being threaded through `let-syntax`/`letrec-syntax` scoping;
  the `letSyn`/`letrecSyn` forms still expand structurally like their non-syntax
  counterparts. (The paper glosses this as "the currently in-scope transformer".)
* Freshness of `r'` is relative to the redex (`r' ∉ refAtoms`) rather than to the whole
  program; the global property is recovered by the Reference Hygiene Criterion, which is
  stated up to alpha.
-/

namespace MacroHygiene

/-- The macro environment: which reference atoms are bound to which transformers. -/
def MacroEnv : Type := RefAtom → Option Transformer

/-- The head of a compound form is "special" if it names a core form or an in-scope
macro. The function-application fallback of Figure 5 fires only when the head is not
special. -/
def headSpecial (Γ : MacroEnv) : UStx → Prop
  | .ident i => i.ref ∈ coreRefAtoms ∨ (Γ i.ref).isSome
  | _ => False

/-- One step of macro expansion (Figure 5), `e ⇝ e'`. Redexes are `ustx` leaves;
congruence holds for k-syntax constructors only. -/
inductive Step (Γ : MacroEnv) : KStx → KStx → Prop where
  -- ⟨c⟩ ⇝ c
  | const (c : Const) :
      Step Γ (.ustx (.const c)) (.const c)
  -- <r b> ⇝ r : a variable reference expands to its reference part
  | var (i : Ident) :
      Step Γ (.ustx (.ident i)) (.var i.ref)
  -- (<r b> args…) ⇝ f (<r b> args…)  where f is the transformer bound to r;
  -- the output is fresh-wrapped (§5.3), making introduced binder parts locally scoped
  | macroCall {r : RefAtom} {b : BndAtom} {args : UStx} {f : Transformer}
      (hf : Γ r = some f) (hr : r ∉ coreRefAtoms) :
      Step Γ (.ustx (.pair (.ident ⟨r, b⟩) args))
        (f (.pair (.ident ⟨r, b⟩) args)).toKStx
  -- (<lambda.r b₀> (<r b>) body) ⇝ (lambda (r') (subst b r' body)), r' fresh
  | lam {b₀ : BndAtom} {r : RefAtom} {b : BndAtom} {body : UStx} {r' : RefAtom}
      (hfresh : r' ∉ body.refAtoms) (hcore : r' ∉ coreRefAtoms) :
      Step Γ
        (.ustx (.list [.ident ⟨.lambdaR, b₀⟩, .list [.ident ⟨r, b⟩], body]))
        (.lam r' (.ustx (subst b r' body)))
  -- (<if.r b₀> test then else) ⇝ (if test then else)
  | ite {b₀ : BndAtom} {t c a : UStx} :
      Step Γ (.ustx (.list [.ident ⟨.ifR, b₀⟩, t, c, a]))
        (.ite (.ustx t) (.ustx c) (.ustx a))
  -- (<let.r b₀> ([<r b> rhs]) body) ⇝ (let ([r' rhs]) (subst b r' body)), r' fresh
  | letE {b₀ : BndAtom} {r : RefAtom} {b : BndAtom} {rhs body : UStx} {r' : RefAtom}
      (hfresh : r' ∉ body.refAtoms) (hcore : r' ∉ coreRefAtoms) :
      Step Γ
        (.ustx (.list [.ident ⟨.letR, b₀⟩, .list [.list [.ident ⟨r, b⟩, rhs]], body]))
        (.letE r' (.ustx rhs) (.ustx (subst b r' body)))
  -- (<letrec.r b₀> ([<r b> rhs]) body)
  --   ⇝ (letrec ([r' (subst b r' rhs)]) (subst b r' body)), r' fresh
  | letrecE {b₀ : BndAtom} {r : RefAtom} {b : BndAtom} {rhs body : UStx} {r' : RefAtom}
      (hfresh : r' ∉ rhs.refAtoms ++ body.refAtoms) (hcore : r' ∉ coreRefAtoms) :
      Step Γ
        (.ustx (.list [.ident ⟨.letrecR, b₀⟩, .list [.list [.ident ⟨r, b⟩, rhs]], body]))
        (.letrecE r' (.ustx (subst b r' rhs)) (.ustx (subst b r' body)))
  -- (<let-syntax.r b₀> ([<r b> rhs]) body), analogous to let
  | letSyn {b₀ : BndAtom} {r : RefAtom} {b : BndAtom} {rhs body : UStx} {r' : RefAtom}
      (hfresh : r' ∉ body.refAtoms) (hcore : r' ∉ coreRefAtoms) :
      Step Γ
        (.ustx (.list
          [.ident ⟨.letSyntaxR, b₀⟩, .list [.list [.ident ⟨r, b⟩, rhs]], body]))
        (.letSyn r' (.ustx rhs) (.ustx (subst b r' body)))
  -- (<letrec-syntax.r b₀> ([<r b> rhs]) body), analogous to letrec
  | letrecSyn {b₀ : BndAtom} {r : RefAtom} {b : BndAtom} {rhs body : UStx} {r' : RefAtom}
      (hfresh : r' ∉ rhs.refAtoms ++ body.refAtoms) (hcore : r' ∉ coreRefAtoms) :
      Step Γ
        (.ustx (.list
          [.ident ⟨.letrecSyntaxR, b₀⟩, .list [.list [.ident ⟨r, b⟩, rhs]], body]))
        (.letrecSyn r' (.ustx (subst b r' rhs)) (.ustx (subst b r' body)))
  -- (<syntax.r b₀> stx) ⇝ (syntax stx)
  | syn {b₀ : BndAtom} {s : UStx} :
      Step Γ (.ustx (.list [.ident ⟨.syntaxR, b₀⟩, s])) (.syn s)
  -- (fun args…) — function application, if none of the above cases apply
  | appE {fn arg : UStx} (h : ¬ headSpecial Γ fn) :
      Step Γ (.ustx (.list [fn, arg])) (.app (.ustx fn) (.ustx arg))
  -- congruence for k-syntax (expansion never descends into `ustx` except via redex rules)
  | congLam {x : RefAtom} {body body' : KStx} :
      Step Γ body body' → Step Γ (.lam x body) (.lam x body')
  | congAppFn {fn fn' arg : KStx} :
      Step Γ fn fn' → Step Γ (.app fn arg) (.app fn' arg)
  | congAppArg {fn arg arg' : KStx} :
      Step Γ arg arg' → Step Γ (.app fn arg) (.app fn arg')
  | congIteT {t t' c a : KStx} :
      Step Γ t t' → Step Γ (.ite t c a) (.ite t' c a)
  | congIteC {t c c' a : KStx} :
      Step Γ c c' → Step Γ (.ite t c a) (.ite t c' a)
  | congIteA {t c a a' : KStx} :
      Step Γ a a' → Step Γ (.ite t c a) (.ite t c a')
  | congLetRhs {x : RefAtom} {rhs rhs' body : KStx} :
      Step Γ rhs rhs' → Step Γ (.letE x rhs body) (.letE x rhs' body)
  | congLetBody {x : RefAtom} {rhs body body' : KStx} :
      Step Γ body body' → Step Γ (.letE x rhs body) (.letE x rhs body')
  | congLetrecRhs {x : RefAtom} {rhs rhs' body : KStx} :
      Step Γ rhs rhs' → Step Γ (.letrecE x rhs body) (.letrecE x rhs' body)
  | congLetrecBody {x : RefAtom} {rhs body body' : KStx} :
      Step Γ body body' → Step Γ (.letrecE x rhs body) (.letrecE x rhs body')
  | congLetSynRhs {x : RefAtom} {rhs rhs' body : KStx} :
      Step Γ rhs rhs' → Step Γ (.letSyn x rhs body) (.letSyn x rhs' body)
  | congLetSynBody {x : RefAtom} {rhs body body' : KStx} :
      Step Γ body body' → Step Γ (.letSyn x rhs body) (.letSyn x rhs body')
  | congLetrecSynRhs {x : RefAtom} {rhs rhs' body : KStx} :
      Step Γ rhs rhs' → Step Γ (.letrecSyn x rhs body) (.letrecSyn x rhs' body)
  | congLetrecSynBody {x : RefAtom} {rhs body body' : KStx} :
      Step Γ body body' → Step Γ (.letrecSyn x rhs body) (.letrecSyn x rhs body')
  | congFresh {bs : List BndAtom} {body body' : KStx} :
      Step Γ body body' → Step Γ (.fresh bs body) (.fresh bs body')

/-- The reflexive-transitive closure `⇝*` of expansion. -/
inductive Steps (Γ : MacroEnv) : KStx → KStx → Prop where
  | refl (t : KStx) : Steps Γ t t
  | head {t u v : KStx} : Step Γ t u → Steps Γ u v → Steps Γ t v

end MacroHygiene
