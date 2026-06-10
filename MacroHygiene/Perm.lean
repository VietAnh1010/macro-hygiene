import MacroHygiene.Syntax

/-!
# Permutations and their lifted action

§5.1.1 of the paper. Permutations are invertible total mappings over atoms, written
`(α ↔ β)` for the transposition of `α` and `β`. They act on identifiers and on both
u-syntax and k-syntax by the homomorphism of Figure 8 (note: permutations apply to bound
occurrences as well). The action lifts to functions by `π • f = π ∘ f ∘ π⁻¹`.

Since the two atom sorts are disjoint, a permutation of atoms is a pair of a permutation
of reference atoms and a permutation of binder atoms (`APerm`). Permutations "with respect
to binder atoms" (used for the Binder Hygiene Criterion) are those whose reference part is
the identity, built with `APerm.ofBnd`.
-/

namespace MacroHygiene

/-- An invertible total mapping over `α` (a permutation, §5.1.1). -/
structure Perm (α : Type) where
  toFun : α → α
  invFun : α → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ a, toFun (invFun a) = a

namespace Perm

variable {α : Type}

instance : CoeFun (Perm α) fun _ => α → α := ⟨Perm.toFun⟩

/-- The identity permutation. -/
protected def id : Perm α := ⟨fun a => a, fun a => a, fun _ => rfl, fun _ => rfl⟩

/-- The inverse `π⁻¹`. -/
def symm (π : Perm α) : Perm α := ⟨π.invFun, π.toFun, π.right_inv, π.left_inv⟩

/-- Composition of permutations. -/
def comp (π ρ : Perm α) : Perm α where
  toFun a := π.toFun (ρ.toFun a)
  invFun a := ρ.invFun (π.invFun a)
  left_inv a := by rw [π.left_inv, ρ.left_inv]
  right_inv a := by rw [ρ.right_inv, π.right_inv]

/-- The underlying function of the transposition `(a ↔ b)`. -/
def swapFun [DecidableEq α] (a b x : α) : α :=
  if x = a then b else if x = b then a else x

theorem swapFun_involutive [DecidableEq α] (a b x : α) :
    swapFun a b (swapFun a b x) = x := by
  unfold swapFun
  by_cases h1 : x = a <;> by_cases h2 : x = b <;> by_cases h3 : b = a <;>
    simp_all

/-- The transposition `(a ↔ b)`: maps `a` and `b` to each other, fixes all other atoms. -/
def swap [DecidableEq α] (a b : α) : Perm α where
  toFun := swapFun a b
  invFun := swapFun a b
  left_inv := swapFun_involutive a b
  right_inv := swapFun_involutive a b

/-- The permutation `(a⃗ ↔ b⃗)` mapping corresponding elements of `as` and `bs` to each
other, as a composition of transpositions. Faithful to the paper's notation when the two
lists have equal length, no duplicates, and are disjoint. -/
def swaps [DecidableEq α] (as bs : List α) : Perm α :=
  (as.zip bs).foldr (fun p π => (swap p.1 p.2).comp π) Perm.id

@[simp] theorem id_apply (a : α) : (Perm.id : Perm α) a = a := rfl

@[simp] theorem swap_left [DecidableEq α] (a b : α) : swap a b a = b := by
  simp [swap, swapFun]

@[simp] theorem swap_right [DecidableEq α] (a b : α) : swap a b b = a := by
  unfold swap swapFun
  by_cases h : b = a <;> simp [h]

theorem swap_not_mem [DecidableEq α] {a b x : α} (ha : x ≠ a) (hb : x ≠ b) :
    swap a b x = x := by
  simp [swap, swapFun, ha, hb]

end Perm

/-- A permutation of atoms: one permutation per (disjoint) atom sort. -/
structure APerm where
  refs : Perm RefAtom
  bnds : Perm BndAtom

namespace APerm

/-- The identity atom permutation. -/
protected def id : APerm := ⟨Perm.id, Perm.id⟩

/-- The inverse `π⁻¹`. -/
def symm (π : APerm) : APerm := ⟨π.refs.symm, π.bnds.symm⟩

/-- Composition of atom permutations. -/
def comp (π ρ : APerm) : APerm := ⟨π.refs.comp ρ.refs, π.bnds.comp ρ.bnds⟩

@[simp] theorem id_refs_apply (r : RefAtom) : (APerm.id.refs) r = r := rfl
@[simp] theorem id_bnds_apply (b : BndAtom) : (APerm.id.bnds) b = b := rfl

@[simp] theorem comp_refs_apply (π ρ : APerm) (r : RefAtom) :
    (π.comp ρ).refs r = π.refs (ρ.refs r) := rfl
@[simp] theorem comp_bnds_apply (π ρ : APerm) (b : BndAtom) :
    (π.comp ρ).bnds b = π.bnds (ρ.bnds b) := rfl

/-- A permutation acting only on reference atoms. -/
def ofRef (π : Perm RefAtom) : APerm := ⟨π, Perm.id⟩

/-- A permutation acting only on binder atoms (the kind quantified over in the Binder
Hygiene Criterion). -/
def ofBnd (π : Perm BndAtom) : APerm := ⟨Perm.id, π⟩

/-- The transposition `(a.r ↔ b.r)` of reference atoms. -/
def swapR (a b : RefAtom) : APerm := ofRef (Perm.swap a b)

/-- The transposition `(a.b ↔ b.b)` of binder atoms. -/
def swapB (a b : BndAtom) : APerm := ofBnd (Perm.swap a b)

/-- The permutation `(a⃗.b ↔ b⃗.b)` of binder atoms. -/
def swapsB (as bs : List BndAtom) : APerm := ofBnd (Perm.swaps as bs)

/-- The permutation `(a⃗.r ↔ b⃗.r)` of reference atoms. -/
def swapsR (as bs : List RefAtom) : APerm := ofRef (Perm.swaps as bs)

/-- Action on identifiers: `π • <r b> = <π•r π•b>` (Figure 8). -/
def permIdent (π : APerm) (i : Ident) : Ident := ⟨π.refs i.ref, π.bnds i.bnd⟩

/-- Action on u-syntax (Figure 8). -/
def permU (π : APerm) : UStx → UStx
  | .ident i => .ident (π.permIdent i)
  | .const c => .const c
  | .nil => .nil
  | .pair s t => .pair (π.permU s) (π.permU t)

/-- Action on k-syntax (Figure 8 and Figure 10). Permutations apply to binding positions
as well, to avoid unintended capture. -/
def permK (π : APerm) : KStx → KStx
  | .const c => .const c
  | .var r => .var (π.refs r)
  | .lam x body => .lam (π.refs x) (π.permK body)
  | .app fn arg => .app (π.permK fn) (π.permK arg)
  | .ite t c a => .ite (π.permK t) (π.permK c) (π.permK a)
  | .letE x rhs body => .letE (π.refs x) (π.permK rhs) (π.permK body)
  | .letrecE x rhs body => .letrecE (π.refs x) (π.permK rhs) (π.permK body)
  | .letSyn x rhs body => .letSyn (π.refs x) (π.permK rhs) (π.permK body)
  | .letrecSyn x rhs body => .letrecSyn (π.refs x) (π.permK rhs) (π.permK body)
  | .syn s => .syn (π.permU s)
  | .ustx s => .ustx (π.permU s)
  | .fresh bs body => .fresh (bs.map π.bnds) (π.permK body)

/-- Action on functions over u-syntax: `π • f = π ∘ f ∘ π⁻¹` (§5.1.1). Inputs that flow
to the output have the `π` canceled by the `π⁻¹`, so e.g. the identity function is fixed
by every permutation. -/
def permFn (π : APerm) (f : UStx → UStx) : UStx → UStx :=
  fun s => π.permU (f (π.symm.permU s))

@[simp] theorem permIdent_id (i : Ident) : APerm.id.permIdent i = i := rfl

@[simp] theorem permU_id (s : UStx) : APerm.id.permU s = s := by
  induction s with
  | ident i => rfl
  | const c => rfl
  | nil => rfl
  | pair s t ihs iht => simp [permU, ihs, iht]

@[simp] theorem permK_id (t : KStx) : APerm.id.permK t = t := by
  induction t with
  | const c => rfl
  | var r => rfl
  | lam x body ih => simp [permK, ih]
  | app fn arg ih₁ ih₂ => simp [permK, ih₁, ih₂]
  | ite t c a ih₁ ih₂ ih₃ => simp [permK, ih₁, ih₂, ih₃]
  | letE x rhs body ih₁ ih₂ => simp [permK, ih₁, ih₂]
  | letrecE x rhs body ih₁ ih₂ => simp [permK, ih₁, ih₂]
  | letSyn x rhs body ih₁ ih₂ => simp [permK, ih₁, ih₂]
  | letrecSyn x rhs body ih₁ ih₂ => simp [permK, ih₁, ih₂]
  | syn s => simp [permK]
  | ustx s => simp [permK]
  | fresh bs body ih => simp [permK, ih, List.map_id'']

theorem permU_comp (π ρ : APerm) (s : UStx) :
    (π.comp ρ).permU s = π.permU (ρ.permU s) := by
  induction s with
  | ident i => rfl
  | const c => rfl
  | nil => rfl
  | pair s t ihs iht => simp [permU, ihs, iht]

theorem permK_comp (π ρ : APerm) (t : KStx) :
    (π.comp ρ).permK t = π.permK (ρ.permK t) := by
  induction t with
  | const c => rfl
  | var r => rfl
  | lam x body ih => simp [permK, ih]
  | app fn arg ih₁ ih₂ => simp [permK, ih₁, ih₂]
  | ite t c a ih₁ ih₂ ih₃ => simp [permK, ih₁, ih₂, ih₃]
  | letE x rhs body ih₁ ih₂ => simp [permK, ih₁, ih₂]
  | letrecE x rhs body ih₁ ih₂ => simp [permK, ih₁, ih₂]
  | letSyn x rhs body ih₁ ih₂ => simp [permK, ih₁, ih₂]
  | letrecSyn x rhs body ih₁ ih₂ => simp [permK, ih₁, ih₂]
  | syn s => simp [permK, permU_comp]
  | ustx s => simp [permK, permU_comp]
  | fresh bs body ih => simp [permK, ih, List.map_map, Function.comp]

@[simp] theorem permU_symm_permU (π : APerm) (s : UStx) :
    π.permU (π.symm.permU s) = s := by
  induction s with
  | ident i => simp [permU, permIdent, symm, Perm.symm, π.refs.right_inv, π.bnds.right_inv]
  | const c => rfl
  | nil => rfl
  | pair s t ihs iht => simp [permU, ihs, iht]

@[simp] theorem permU_permU_symm (π : APerm) (s : UStx) :
    π.symm.permU (π.permU s) = s := by
  induction s with
  | ident i => simp [permU, permIdent, symm, Perm.symm, π.refs.left_inv, π.bnds.left_inv]
  | const c => rfl
  | nil => rfl
  | pair s t ihs iht => simp [permU, ihs, iht]

end APerm

end MacroHygiene
