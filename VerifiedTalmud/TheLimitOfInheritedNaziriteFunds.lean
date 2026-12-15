import VerifiedTalmud.Catalog
/-! 27b:5. Restrict attention to the cited son and father case. Allocation earmarks funds for a specific offering. Compare the precedent with the sin offering under discussion, where paternal funds cannot discharge the obligation. -/
namespace Talmud.TheLimitOfInheritedNaziriteFunds
open Catalog

def words : List String := ["אבל", "יוצא", "במעות", "שהפריש", "אביו", "אפילו", "מן", "הקלה", "על", "החמורה", "או", "מן", "החמורה", "על", "הקלה", "שהרי", "אדם", "מגלח", "נזירותיו", "על", "מעות", "שהפריש", "אביו", "בזמן", "שהן", "סתומים", "ולא", "בזמן", "שהן", "מפורשין", "תלמוד", "לומר", "קרבנו", "בקרבנו", "הוא", "יוצא", "ואין", "יוצא", "בקרבן", "אביו"]

abbrev usable (nazir allocated : Bool) := nazir && !allocated

theorem textualCase (a : Bool) :
    ((words.drop 15).take 15 = ["שהרי", "אדם", "מגלח", "נזירותיו", "על", "מעות", "שהפריש", "אביו", "בזמן", "שהן", "סתומים", "ולא", "בזמן", "שהן", "מפורשין"]) ∧
    (usable true a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 33).take 7 = ["בקרבנו", "הוא", "יוצא", "ואין", "יוצא", "בקרבן", "אביו"]) ∧
    (usable true a ≠ usable false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheLimitOfInheritedNaziriteFunds
