import VerifiedTalmud.Catalog
/-! 21a:4. The reconciliation of Rav Huna’s rulings turns on potential rental loss. For a positive daily rate and duration the simplified loss is positive. In the case where the owner would not have rented it out, the stated rental loss remains zero. Other damage is outside the calculation. -/
namespace Talmud.TheCourtyardOfferedForRent
open Catalog

def words : List String := ["תרתי", "הא", "דקיימא", "לאגרא", "הא", "דלא", "קיימא", "לאגרא"]

abbrev loss332 (rentable : Bool) (days rate : Nat) := if rentable then days * rate else 0

theorem textualCase (d r : Nat) :
    ((words.drop 0).take 4 = ["תרתי", "הא", "דקיימא", "לאגרא"]) ∧
    (0 < d → 0 < r → 0 < loss332 true d r) := by
  refine ⟨by decide, ?_⟩
  intro hd hr; exact Nat.mul_pos hd hr

theorem consequence (d r : Nat) :
    ((words.drop 4).take 4 = ["הא", "דלא", "קיימא", "לאגרא"]) ∧
    (loss332 false d r = 0) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.TheCourtyardOfferedForRent
