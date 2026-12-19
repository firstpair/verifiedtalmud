import VerifiedTalmud.Catalog
/-! 62a:7. Taking possession. A proper rental. -/
namespace Talmud.ConcernAboutTakingPossession
open Catalog

def words : List String := ["מ\"ט", "אילימא", "משום", "דסבר", "דלמא", "אתי", "לאחזוקי", "ברשותו", "הניחא", "למ\"ד", "שכירות", "בריאה", "בעינן"]

abbrev reason3884 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 7 = ["אילימא", "משום", "דסבר", "דלמא", "אתי", "לאחזוקי", "ברשותו"]) ∧
    (reason3884 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["הניחא", "למ\"ד", "שכירות", "בריאה", "בעינן"]) ∧
    (reason3884 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConcernAboutTakingPossession
