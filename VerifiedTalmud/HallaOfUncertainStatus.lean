import VerifiedTalmud.Catalog
/-! 7a:1. The flag says whether its purity is uncertain. Ḥalla of uncertain status. -/
namespace Talmud.HallaOfUncertainStatus
open Catalog

def words : List String := ["וחלתה", "תלויה", "לא", "אוכלין", "ולא", "שורפין", "באיזה", "ספק", "אמרו", "בספק", "חלה", "מאי", "ספק", "חלה"]

abbrev disposal2900 (uncertain : Bool) : String := if uncertain then "suspended" else "eaten or burned"

theorem textualCase  :
    ((words.drop 0).take 6 = ["וחלתה", "תלויה", "לא", "אוכלין", "ולא", "שורפין"]) ∧
    (disposal2900 true = "suspended") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["באיזה", "ספק", "אמרו", "בספק", "חלה"]) ∧
    (disposal2900 true = "suspended") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HallaOfUncertainStatus
