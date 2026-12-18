import VerifiedTalmud.Catalog
/-! 14a:13–14. Contact means the second piece touches the relevant medium. Liquid means an effective impure liquid intermediary. Hold liquid transmission fixed and vary only the direct food-to-food rule. -/
namespace Talmud.MeatWithOrWithoutLiquid
open Catalog

def paragraph13 : List String := ["הכא", "במאי", "עסקינן", "דאיכא", "משקין", "בהדי", "בשר", "דקא", "מיטמא", "מחמת", "משקין"]
def paragraph14 : List String := ["אי", "הכי", "האי", "עם", "הבשר", "שנטמא", "באב", "הטומאה", "עם", "הבשר", "ומשקין", "מיבעי", "ליה", "אלא", "נהי", "דאין", "אוכל", "מטמא", "אוכל", "מדאורייתא", "מדרבנן", "מיהו", "מטמא:"]

def words : List String := paragraph13 ++ paragraph14
abbrev transfer1971 (contact liquid decree : Bool) := contact && (liquid || decree)

theorem textualCase (c d : Bool) :
    ((words.drop 3).take 8 = ["דאיכא", "משקין", "בהדי", "בשר", "דקא", "מיטמא", "מחמת", "משקין"]) ∧
    (transfer1971 c true d ≠ transfer1971 c false d ↔ c = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

theorem consequence (c l : Bool) :
    ((words.drop 24).take 10 = ["אלא", "נהי", "דאין", "אוכל", "מטמא", "אוכל", "מדאורייתא", "מדרבנן", "מיהו", "מטמא:"]) ∧
    (transfer1971 c l true ≠ transfer1971 c l false ↔ c = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

end Talmud.MeatWithOrWithoutLiquid
