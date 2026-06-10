import MacroHygiene.Perm

/-!
# The `subst` helper

Figure 6 of the paper. When a binding form expands, a freshly generated reference atom
`r'` is chosen for the binding position, and `subst b r'` replaces the *reference part* of
every identifier whose *binder part* is `b` — i.e. exactly the identifiers captured by the
binding — so that they now refer to the new binding form.
-/

namespace MacroHygiene

/-- `subst b r stx` replaces the reference part of identifiers in `stx` whose binder part
is `b` with `r` (Figure 6). -/
def subst (b : BndAtom) (r : RefAtom) : UStx → UStx
  | .ident i => if i.bnd = b then .ident ⟨r, i.bnd⟩ else .ident i
  | .const c => .const c
  | .nil => .nil
  | .pair s t => .pair (subst b r s) (subst b r t)

@[simp] theorem subst_const (b : BndAtom) (r : RefAtom) (c : Const) :
    subst b r (.const c) = .const c := rfl

@[simp] theorem subst_nil (b : BndAtom) (r : RefAtom) : subst b r .nil = .nil := rfl

@[simp] theorem subst_pair (b : BndAtom) (r : RefAtom) (s t : UStx) :
    subst b r (.pair s t) = .pair (subst b r s) (subst b r t) := rfl

/-- An identifier whose binder part matches is redirected to `r`. -/
@[simp] theorem subst_ident_eq (b : BndAtom) (r : RefAtom) (i : Ident) (h : i.bnd = b) :
    subst b r (.ident i) = .ident ⟨r, i.bnd⟩ := by simp [subst, h]

/-- An identifier whose binder part does not match is left alone. -/
@[simp] theorem subst_ident_ne (b : BndAtom) (r : RefAtom) (i : Ident) (h : i.bnd ≠ b) :
    subst b r (.ident i) = .ident i := by simp [subst, h]

end MacroHygiene
