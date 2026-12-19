import VerifiedTalmud.Catalog
/-! 106b:15. Could answer. One of several. -/
namespace Talmud.OneOfTwoOrThree
open Catalog

def words : List String := ["אמרי", "וליטעמיך", "לישני", "ליה", "בשותף", "שטבח", "שלא", "מדעת", "חבירו", "אלא", "חדא", "מתרי", "ותלתא", "נקט"]

abbrev chose5140 : Bool := true

theorem textualCase  :
    ((words.drop 2).take 7 = ["לישני", "ליה", "בשותף", "שטבח", "שלא", "מדעת", "חבירו"]) ∧
    (chose5140 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["אלא", "חדא", "מתרי", "ותלתא", "נקט"]) ∧
    (chose5140 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneOfTwoOrThree
