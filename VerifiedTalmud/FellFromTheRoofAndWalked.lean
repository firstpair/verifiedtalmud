import VerifiedTalmud.Catalog
/-! 51b:10. It requires inspection, but no twenty-four-hour wait. The first flag marks that it stood, the second that it walked. Walking removes even the need for inspection. -/
namespace Talmud.FellFromTheRoofAndWalked
open Catalog

def words : List String := ["(והלכתא", "היכא", "דנפלה", "מן", "הגג", "בדלא", "ידעה", "ועמדה", "ולא", "הלכה", "צריכה", "בדיקה", "ואינה", "צריכה", "מעת", "לעת", "ואם", "הלכה", "אפילו", "בדיקה", "נמי", "לא", "צריכה)"]

abbrev needsInspection (stood walked : Bool) : Bool := stood && !walked
abbrev waitHours (needsWait : Bool) : Nat := if needsWait then 24 else 0

theorem textualCase  :
    ((words.drop 10).take 6 = ["צריכה", "בדיקה", "ואינה", "צריכה", "מעת", "לעת"]) ∧
    (needsInspection true false = true ∧ waitHours false = 0 ∧ waitHours true = 24) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 16).take 6 = ["ואם", "הלכה", "אפילו", "בדיקה", "נמי", "לא"]) ∧
    (needsInspection s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FellFromTheRoofAndWalked
