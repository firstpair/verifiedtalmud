import VerifiedTalmud.Catalog
/-! 3a:1–4. No inquiry. Borrowers. -/
namespace Talmud.NotLockDoorToBorrowers
open Catalog

def paragraph1 : List String := ["שנאמר", "(ויקרא", "כד,", "כב)", "משפט", "אחד", "יהיה", "לכם", "ומה", "טעם", "אמרו", "דיני", "ממונות", "לא", "בעינן", "דרישה", "וחקירה", "כדי", "שלא", "תנעול", "דלת", "בפני", "לווין"]
def paragraph2 : List String := ["אלא", "מעתה", "טעו", "לא", "ישלמו", "כל", "שכן", "אתה", "נועל", "דלת", "בפני", "לווין"]
def paragraph3 : List String := ["אי", "הכי", "תרתי", "קתני", "דיני", "ממונות", "בשלשה", "הדיוטות", "גזילות", "וחבלות", "בשלשה", "מומחין"]
def paragraph4 : List String := ["ועוד", "שלשה", "שלשה", "למה", "לי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev inquiry5541 : Bool := false

theorem textualCase  :
    ((words.drop 11).take 6 = ["דיני", "ממונות", "לא", "בעינן", "דרישה", "וחקירה"]) ∧
    (inquiry5541 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 6 = ["כדי", "שלא", "תנעול", "דלת", "בפני", "לווין"]) ∧
    (inquiry5541 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotLockDoorToBorrowers
