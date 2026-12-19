import VerifiedTalmud.Catalog
/-! 37a:8. Not. By carrying. -/
namespace Talmud.NotDefileByCarrying
open Catalog

def words : List String := ["לא", "לטמויה", "לההיא", "טיפה", "במשא"]

abbrev carry5430 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["לא", "לטמויה"]) ∧
    (carry5430 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["לההיא", "טיפה", "במשא"]) ∧
    (carry5430 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotDefileByCarrying
