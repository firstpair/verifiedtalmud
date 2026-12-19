import VerifiedTalmud.Catalog
/-! 102b:1. Not to expound them. Did they repent? -/
namespace Talmud.WillTheyRepent
open Catalog

def words : List String := ["דאיתפח", "הדר", "קא", "דריש", "אמרי", "לא", "קבילת", "עלך", "דלא", "דרשת", "בהו", "אמר", "אינהו", "מי", "הדרו", "בהו", "דאנא", "אהדר", "בי"]

abbrev repents3662 : Bool := false

theorem textualCase  :
    ((words.drop 5).take 6 = ["לא", "קבילת", "עלך", "דלא", "דרשת", "בהו"]) ∧
    (repents3662 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 7 = ["אינהו", "מי", "הדרו", "בהו", "דאנא", "אהדר", "בי"]) ∧
    (repents3662 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WillTheyRepent
