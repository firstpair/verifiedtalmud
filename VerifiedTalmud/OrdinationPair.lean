import VerifiedTalmud.Catalog

namespace Talmud.OrdinationPair
open Catalog
set_option autoImplicit false

def fits (candidate : Person) (here otherHere ordained otherOrdained : Bool) :=
  candidate = «rabbi-yonatan-b-akhmai» ∧ here ≠ otherHere ∧
    ordained = here ∧ otherOrdained = otherHere

theorem inference (a b x y : Bool) (h : fits «rabbi-yonatan-b-akhmai» a b x y) :
    x ≠ y ∧ (x = true ↔ b = false) := by
  unfold fits at h
  grind

theorem unresolved (x : Bool) :
    ∃ a b y, fits «rabbi-yonatan-b-akhmai» a b x y := by
  exact ⟨x,!x,!x,by cases x <;> simp [fits]⟩

end Talmud.OrdinationPair
