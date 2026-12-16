import VerifiedTalmud.Catalog
/-! 31b:7. The identical unpointed word introduces the expansion and the request to specify wages. Represent the homily as a necessary condition on giving. It leaves a request without a gift logically possible. -/
namespace Talmud.TheWagesWordplay
open Catalog

def words : List String := ["נקבה", "אין", "עמה", "כלום", "נקבה", "נקייה", "באה", "עד", "דאמרה", "מזוני", "לא", "יהבי", "לה", "דכתיב", "(בראשית", "ל,", "כח)", "נקבה", "שכרך", "עלי", "ואתנה"]

abbrev gloss190 := (words.drop 4).take 1
abbrev wages190 := (words.drop 17).take 1
abbrev request190 (asked supplied : Bool) := asked = false → supplied = false

theorem textualCase  :
    ((words.drop 4).take 3 = ["נקבה", "נקייה", "באה"] ∧
     (words.drop 17).take 4 = ["נקבה", "שכרך", "עלי", "ואתנה"]) ∧
    (gloss190 = ["נקבה"] ∧ wages190 = ["נקבה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a g : Bool) :
    ((words.drop 7).take 6 = ["עד", "דאמרה", "מזוני", "לא", "יהבי", "לה"]) ∧
    ((request190 a g → g = true → a = true) ∧ request190 true false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases g <;> decide

end Talmud.TheWagesWordplay
