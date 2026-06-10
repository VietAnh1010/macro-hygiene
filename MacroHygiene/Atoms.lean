/-!
# Atoms, diatomic identifiers, and constants

Following Michael D. Adams, *Towards the Essence of Hygiene* (POPL 2015), §4.6.

Identifiers are *diatomic*: a pair `<r b>` of a *reference atom* `r` (what the identifier
refers to if it ends up in a reference position) and a *binder atom* `b` (which identifiers
can capture each other if it ends up in a binding position). The two sorts of atoms are
drawn from mutually disjoint domains, which we enforce here with distinct structure types.
-/

namespace MacroHygiene

/-- Reference atoms (`x.r` in the paper's notation). -/
structure RefAtom where
  val : Nat
  deriving DecidableEq, Repr

/-- Binder atoms (`x.b` in the paper's notation). Disjoint from `RefAtom` by construction. -/
structure BndAtom where
  val : Nat
  deriving DecidableEq, Repr

/-- Diatomic identifier `<r b>` (§4.6). -/
structure Ident where
  ref : RefAtom
  bnd : BndAtom
  deriving DecidableEq, Repr

/-- Constants `c ::= #f | #t | 1 | 2 | ⋯` (Figure 2). -/
inductive Const where
  | bool (b : Bool)
  | num (n : Nat)
  deriving DecidableEq, Repr

/-! Reserved reference atoms naming the core forms (`lambda.r`, `if.r`, …).

Figure 5 notes that binding forms always use *fresh* reference atoms, so freshly
generated atoms never collide with these constants; we reserve small numerals for them. -/

namespace RefAtom

def lambdaR : RefAtom := ⟨0⟩
def ifR : RefAtom := ⟨1⟩
def letR : RefAtom := ⟨2⟩
def letrecR : RefAtom := ⟨3⟩
def letSyntaxR : RefAtom := ⟨4⟩
def letrecSyntaxR : RefAtom := ⟨5⟩
def syntaxR : RefAtom := ⟨6⟩

end RefAtom

/-- The reference atoms reserved for core forms. -/
def coreRefAtoms : List RefAtom :=
  [.lambdaR, .ifR, .letR, .letrecR, .letSyntaxR, .letrecSyntaxR, .syntaxR]

end MacroHygiene
