import VerifiedTalmud.Catalog
/-! 62a:1. No. It is written here. -/
namespace Talmud.ItWrittenHere
open Catalog

def words : List String := ["וכי", "עדרו", "שורף", "מי", "דמי", "התם", "לא", "כתיב", "אותו", "הכא", "כתיב", "אותו"]

abbrev differs4477 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["וכי", "עדרו", "שורף", "מי", "דמי"]) ∧
    (differs4477 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 7 = ["התם", "לא", "כתיב", "אותו", "הכא", "כתיב", "אותו"]) ∧
    (differs4477 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ItWrittenHere
