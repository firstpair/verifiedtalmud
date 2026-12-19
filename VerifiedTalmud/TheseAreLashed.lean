import VerifiedTalmud.Catalog
/-! 13a:8. Sister. To a high priest. -/
namespace Talmud.TheseAreLashed
open Catalog

def words : List String := ["מתני׳", "ואלו", "הן", "הלוקין", "הבא", "על", "אחותו", "ועל", "אחות", "אביו", "ועל", "אחות", "אמו", "ועל", "אחות", "אשתו", "ועל", "אשת", "אחיו", "ועל", "אשת", "אחי", "אביו", "ועל", "הנדה", "אלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט", "ממזרת", "ונתינה", "לישראל", "בת", "ישראל", "לנתין", "ולממזר"]

abbrev lashed4392 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 6 = ["ואלו", "הן", "הלוקין", "הבא", "על", "אחותו"]) ∧
    (lashed4392 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 3 = ["אלמנה", "לכהן", "גדול"]) ∧
    (lashed4392 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheseAreLashed
