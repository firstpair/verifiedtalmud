import VerifiedTalmud.Catalog
/-! 43a:7. The flags say whether one tooth is left alone and whether it was prepared for use. Only if prepared for a lamp or stretching. -/
namespace Talmud.TeethPreparedForALamp
open Catalog

def words : List String := ["אלא", "מהכא", "דקתני", "וכולן", "שניטלו", "אחת", "אחת", "בפני", "עצמן", "טמאות", "ואע\"ג", "דלא", "התקינה", "אימא", "סיפא", "אחת", "והתקינה", "לנר", "או", "למיתוח", "טמאה", "התקינה", "אין", "לא", "התקינה", "לא"]

abbrev impure2584 (single prepared : Bool) : Bool := !single || prepared

theorem textualCase  :
    ((words.drop 3).take 7 = ["וכולן", "שניטלו", "אחת", "אחת", "בפני", "עצמן", "טמאות"]) ∧
    (impure2584 false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 6 = ["אחת", "והתקינה", "לנר", "או", "למיתוח", "טמאה"]) ∧
    (impure2584 true true = true ∧ impure2584 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TeethPreparedForALamp
