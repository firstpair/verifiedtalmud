import VerifiedTalmud.Catalog
/-! 8a:8–9. Compare the two animal choices in the objection. True denotes the ewe and false the female goat. In the two-option comparison a leniency would add an allowed choice. Keep the numbered identification of Rav Kahana open. -/
namespace Talmud.ARestrictionIsNotALeniency
open Catalog

def paragraph8 : List String := ["דמייתי", "שעירה", "ולא", "כשבה"]
def paragraph9 : List String := ["אמר", "רב", "כהנא", "אנן", "חלק", "להקל", "קאמרינן", "והאי", "חלק", "להחמיר", "הוא"]

def words : List String := paragraph8 ++ paragraph9
abbrev allowed (restricted ewe : Bool) := !(restricted && ewe)

theorem textualCase (e : Bool) :
    ((words.drop 0).take 4 = ["דמייתי", "שעירה", "ולא", "כשבה"]) ∧
    (allowed false e ≠ allowed true e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    ((words.drop 4).take 11 = ["אמר", "רב", "כהנא", "אנן", "חלק", "להקל", "קאמרינן", "והאי", "חלק", "להחמיר", "הוא"]) ∧
    ((¬ ∃ e : Bool, allowed true e = true ∧ allowed false e = false) ∧ allowed false true ≠ allowed true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ARestrictionIsNotALeniency
