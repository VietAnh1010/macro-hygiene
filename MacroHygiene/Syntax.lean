import MacroHygiene.Atoms

/-!
# U-syntax and K-syntax

Figure 2 of the paper, plus the `fresh` form of §5.3.

* *U-syntax* (`UStx`) is the inner, partially expanded part of the program whose binding
  structure is still **u**nknown: plain s-expressions over identifiers and constants.
* *K-syntax* (`KStx`) is the outer, fully expanded part whose binding structure is
  **k**nown. U-syntax waiting to expand embeds into k-syntax via `KStx.ustx`, and after
  expansion binding positions hold reference atoms.

Simplifications relative to the paper (each is mechanical to generalize):
* vector forms `(lambda (i⃗) ast⃗)` are restricted to a single binder and a single body;
* function application takes a single argument;
* `syntax-case` and its pattern language are omitted — macro transformers are modeled
  semantically (as functions on syntax) in `Expansion.lean`, matching §5's treatment of
  transformers as arbitrary computable functions.
-/

namespace MacroHygiene

/-- U-syntax (Figure 2): `stx ::= i | c | () | (stx . stx)`. -/
inductive UStx where
  | ident (i : Ident)
  | const (c : Const)
  | nil
  | pair (car cdr : UStx)
  deriving DecidableEq, Repr

namespace UStx

/-- Encode a proper list `(s₁ s₂ … sₙ)` as nested pairs. -/
def list : List UStx → UStx
  | [] => .nil
  | s :: ss => .pair s (list ss)

/-- Reference atoms occurring in a u-syntax term. -/
def refAtoms : UStx → List RefAtom
  | .ident i => [i.ref]
  | .const _ => []
  | .nil => []
  | .pair s t => s.refAtoms ++ t.refAtoms

/-- Binder atoms occurring in a u-syntax term. Since u-syntax has no binding structure
and its alpha equivalence is trivial, this coincides with its support w.r.t. binder
atoms (§5.1.2). -/
def bndAtoms : UStx → List BndAtom
  | .ident i => [i.bnd]
  | .const _ => []
  | .nil => []
  | .pair s t => s.bndAtoms ++ t.bndAtoms

end UStx

/-- K-syntax (Figure 2), with binding positions holding reference atoms (§4.6) and the
`fresh` scoping construct for binder atoms (§5.3, Figure 10). `ustx` embeds not yet
expanded code. -/
inductive KStx where
  | const (c : Const)
  | var (r : RefAtom)
  | lam (param : RefAtom) (body : KStx)
  | app (fn arg : KStx)
  | ite (tst thn els : KStx)
  | letE (x : RefAtom) (rhs body : KStx)
  | letrecE (x : RefAtom) (rhs body : KStx)
  | letSyn (x : RefAtom) (rhs body : KStx)
  | letrecSyn (x : RefAtom) (rhs body : KStx)
  | syn (s : UStx)
  | ustx (s : UStx)
  | fresh (bs : List BndAtom) (body : KStx)
  deriving DecidableEq, Repr

namespace KStx

/-- Reference atoms occurring in a k-syntax term (including binding positions). -/
def refAtoms : KStx → List RefAtom
  | .const _ => []
  | .var r => [r]
  | .lam x body => x :: body.refAtoms
  | .app fn arg => fn.refAtoms ++ arg.refAtoms
  | .ite t c a => t.refAtoms ++ c.refAtoms ++ a.refAtoms
  | .letE x rhs body => x :: (rhs.refAtoms ++ body.refAtoms)
  | .letrecE x rhs body => x :: (rhs.refAtoms ++ body.refAtoms)
  | .letSyn x rhs body => x :: (rhs.refAtoms ++ body.refAtoms)
  | .letrecSyn x rhs body => x :: (rhs.refAtoms ++ body.refAtoms)
  | .syn s => s.refAtoms
  | .ustx s => s.refAtoms
  | .fresh _ body => body.refAtoms

/-- Binder atoms occurring in a k-syntax term (a syntactic over-approximation of the
support w.r.t. binder atoms). -/
def bndAtoms : KStx → List BndAtom
  | .const _ => []
  | .var _ => []
  | .lam _ body => body.bndAtoms
  | .app fn arg => fn.bndAtoms ++ arg.bndAtoms
  | .ite t c a => t.bndAtoms ++ c.bndAtoms ++ a.bndAtoms
  | .letE _ rhs body => rhs.bndAtoms ++ body.bndAtoms
  | .letrecE _ rhs body => rhs.bndAtoms ++ body.bndAtoms
  | .letSyn _ rhs body => rhs.bndAtoms ++ body.bndAtoms
  | .letrecSyn _ rhs body => rhs.bndAtoms ++ body.bndAtoms
  | .syn s => s.bndAtoms
  | .ustx s => s.bndAtoms
  | .fresh bs body => bs ++ body.bndAtoms

end KStx

end MacroHygiene
