import VerifiedTalmud.Catalog
/-! 92a:7. INFERENCE Use the ten-cubit height and the two-thirds below the carrying point assumed in the discussion, with six handbreadths per cubit. -/
namespace Talmud.LeviticalClearance
open Catalog

def model (reporter exemplar : Person) (load below clear : Nat) :=
  reporter = «rav» ∧ exemplar = «moses» ∧ 3*below = 2*load ∧ below + clear = 60

theorem reported (x y : Nat) (h : model «rav» «moses» 60 x y) : y = 20 ∧ y > 10 := by
  obtain ⟨_,_,_,_⟩ := h
  omega

theorem criterion (n x y : Nat) (h : model «rav» «moses» n x y) :
    y > 10 ↔ n < 75 := by
  obtain ⟨_,_,_,_⟩ := h
  omega

end Talmud.LeviticalClearance
