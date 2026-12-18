import VerifiedTalmud.Catalog
/-! 11b:1. Beit Shammai; the flag says whether a dispute follows. Not like the unattributed. -/
namespace Talmud.UnattributedThenDispute
open Catalog

def words : List String := ["בית", "שמאי", "היא", "דאמרי", "מעין", "אחד", "הוא", "וסתם", "לן", "תנא", "כב\"ש", "סתם", "ואחר", "כך", "מחלוקת", "הוא", "וכל", "סתם", "ואח\"כ", "מחלוקת", "אין", "הלכה", "כסתם"]

abbrev halakha3293 (thenDispute : Bool) : Bool := !thenDispute

theorem textualCase  :
    ((words.drop 0).take 7 = ["בית", "שמאי", "היא", "דאמרי", "מעין", "אחד", "הוא"]) ∧
    (halakha3293 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 7 = ["וכל", "סתם", "ואח\"כ", "מחלוקת", "אין", "הלכה", "כסתם"]) ∧
    (halakha3293 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnattributedThenDispute
