import VerifiedTalmud.Catalog
/-! 15a:1–2. The flag says whether a priest. Lashed. -/
namespace Talmud.PriestRapistLashed
open Catalog

def paragraph1 : List String := ["אמרו", "לו", "אמרת", "אמר", "להו", "לא", "אמר", "רבה", "האלהים", "אמרה", "וכתיבא", "ותנינא", "כתיבא", "(במדבר", "ה,", "ב)", "וישלחו", "מן", "המחנה", "[וגו']", "ולא", "יטמאו", "את", "מחניהם", "תנינא", "הבא", "למקדש", "טמא"]
def paragraph2 : List String := ["אלא", "מאי", "טעמא", "קא", "הדר", "ביה", "משום", "דקשיא", "ליה", "אונס", "דתניא", "אונס", "שגירש", "אם", "ישראל", "הוא", "מחזיר", "ואינו", "לוקה", "אם", "כהן", "הוא", "לוקה", "ואינו", "מחזיר"]

def words : List String := paragraph1 ++ paragraph2
abbrev lashed4273 (priest : Bool) : Bool := priest

theorem textualCase  :
    ((words.drop 39).take 8 = ["אונס", "שגירש", "אם", "ישראל", "הוא", "מחזיר", "ואינו", "לוקה"]) ∧
    (lashed4273 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 47).take 6 = ["אם", "כהן", "הוא", "לוקה", "ואינו", "מחזיר"]) ∧
    (lashed4273 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestRapistLashed
