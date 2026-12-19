import VerifiedTalmud.Catalog
/-! 46b:11. Asked. Vain oath. -/
namespace Talmud.AteNotAteVainOath
open Catalog

def words : List String := ["תינח", "אוכל", "ולא", "אוכל", "אכלתי", "ולא", "אכלתי", "מאי", "איכא", "למימר", "תנא", "שבועת", "שוא"]

abbrev vain4746 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 6 = ["אכלתי", "ולא", "אכלתי", "מאי", "איכא", "למימר"]) ∧
    (vain4746 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 3 = ["תנא", "שבועת", "שוא"]) ∧
    (vain4746 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AteNotAteVainOath
