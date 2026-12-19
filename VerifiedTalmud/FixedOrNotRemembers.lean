import VerifiedTalmud.Catalog
/-! 149a:11. Difference. Also remembers. -/
namespace Talmud.FixedOrNotRemembers
open Catalog

def words : List String := ["מ\"ש", "הקבוע", "בכותל", "דאדהכי", "והכי", "מדכר", "שאינו", "קבוע", "נמי", "אדהכי", "והכי", "מדכר"]

abbrev remembers4745 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["מ\"ש", "הקבוע", "בכותל"]) ∧
    (remembers4745 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["שאינו", "קבוע", "נמי", "אדהכי", "והכי", "מדכר"]) ∧
    (remembers4745 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FixedOrNotRemembers
