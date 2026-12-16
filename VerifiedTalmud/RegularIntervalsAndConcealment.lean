import VerifiedTalmud.Catalog
/-! 77a:1. The classification in this historical betrothal discussion turns on predictable timing and presumed ability to conceal the condition. Irregular timing is treated as apparent for this legal comparison. This is a textual classification only. -/
namespace Talmud.RegularIntervalsAndConcealment
open Catalog

def words : List String := ["ונכפה", "כמומין", "שבסתר", "דמי", "והני", "מילי", "דקביע", "ליה", "זמן", "אבל", "לא", "קביע", "ליה", "כמומין", "שבגלוי", "דמי:"]

abbrev classified663 (regular : Bool) := if regular then "hidden" else "apparent"

theorem textualCase (r : Bool) :
    ((words.drop 4).take 5 = ["והני", "מילי", "דקביע", "ליה", "זמן"]) ∧
    (classified663 r = "hidden" ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 9).take 7 = ["אבל", "לא", "קביע", "ליה", "כמומין", "שבגלוי", "דמי:"]) ∧
    (classified663 r = "apparent" ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RegularIntervalsAndConcealment
