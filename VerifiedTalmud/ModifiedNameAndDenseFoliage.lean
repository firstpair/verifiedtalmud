import VerifiedTalmud.Catalog
/-! 33a:2. Compare the suggested rejection of a modified name with the answer’s foliage criterion. Assume a myrtle meeting the remaining conditions. Hold the modifier arbitrary and vary the physical condition specified by the verse. -/
namespace Talmud.ModifiedNameAndDenseFoliage
open Catalog

def words : List String := ["פשיטא", "מהו", "דתימא", "הואיל", "ואית", "ליה", "שם", "לווי", "לא", "מתכשר", "קא", "משמע", "לן", "ואימא", "הכי", "נמי", "עץ", "עבות", "אמר", "רחמנא", "מכל", "מקום"]

abbrev fits (dense modifier strictName : Bool) := dense && !(strictName && modifier)

theorem textualCase (d m : Bool) :
    ((words.drop 3).take 7 = ["הואיל", "ואית", "ליה", "שם", "לווי", "לא", "מתכשר"] ∧
     (words.drop 16).take 6 = ["עץ", "עבות", "אמר", "רחמנא", "מכל", "מקום"]) ∧
    (fits d m true ≠ fits d m false ↔ d = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 16).take 6 = ["עץ", "עבות", "אמר", "רחמנא", "מכל", "מקום"]) ∧
    (fits false m false = false ∧ fits true m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ModifiedNameAndDenseFoliage
