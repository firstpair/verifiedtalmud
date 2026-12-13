import VerifiedTalmud.Catalog

namespace Talmud.LampHeight
open Catalog
set_option autoImplicit false

/-! The disputed preference and an independent disqualifying
height are different tests, measured in different units. -/
inductive Test where | placement | validity
def source : Test → Person
  | .placement => «rava»
  | .validity => «rabbi-natan-b-manyumi»

def passes (t : Test) (unit h : Nat) :=
  match t with
  | .placement => h ≤ 10
  | .validity => h ≤ 20 * unit

theorem gap (u h : Nat) :
    passes .validity u h ∧ ¬passes .placement u h ↔ 10 < h ∧ h ≤ 20*u := by
  simp [passes]
  omega

theorem discriminates (u : Nat) (hu : 0 < u) (t : Test) :
    (∃ h, 10 < h ∧ passes t u h) ↔ source t = «rabbi-natan-b-manyumi» := by
  cases t
  · constructor
    · rintro ⟨h,k,d⟩
      exact False.elim (Nat.not_le.mpr k d)
    · exact fun h => False.elim ((by decide : «rava» ≠ «rabbi-natan-b-manyumi») h)
  · exact iff_of_true ⟨11,by decide,by simp [passes]; omega⟩ rfl

/-- Raising the lamp would be a valid objection only if an
alternative was both available and required. -/
def compatible (higher required : Prop) := ¬(higher ∧ required)

theorem missing_premise (required : Prop) :
    (∀ higher, compatible higher required → ¬higher) ↔ required := by
  constructor
  · intro h
    exact Classical.byContradiction fun k =>
      h True (fun p => k p.2) trivial
  · exact fun h _ k g => k ⟨g,h⟩

theorem no_deduction :
    ¬ ∃ f : Prop → Prop, ∀ a b, f (compatible a b) ↔ a := by
  rintro ⟨f,k⟩
  have h := k True False
  have i := k False False
  simp [compatible] at h i
  contradiction

end Talmud.LampHeight
