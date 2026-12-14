import VerifiedTalmud.Catalog
/-! 8b:6–8. The mishna says less than ten handbreadths. The first flag distinguishes walking from other use. Walking with difficulty counts and use with difficulty does not. -/
namespace Talmud.ShallowPoolWalkedThrough
open Catalog

def paragraph6 : List String := ["ולא", "תימא", "דחויי", "קא", "מדחינא", "לך", "אלא", "דוקא", "קאמינא", "לך", "דתנן", "אם", "היה", "רקק", "מים", "ורשות", "הרבים", "מהלכת", "בו", "הזורק", "לתוכה", "ד'", "אמות", "חייב", "וכמה", "הוא", "רקק", "מים", "פחות", "מי'", "טפחים", "ורקק", "מים", "שרה\"ר", "מהלכת", "בו", "הזורק", "לתוכו", "ד'", "אמות", "חייב"]
def paragraph7 : List String := ["בשלמא", "רקק", "רקק", "תרי", "זימני", "חד", "בימות", "החמה", "וחד", "בימות", "הגשמים", "וצריכא", "דאי", "אשמעינן", "בימות", "החמה", "דעבידי", "אינשי", "לקרורי", "נפשיהו", "אבל", "בימות", "הגשמים", "אימא", "לא", "ואי", "אשמעינן", "בימות", "הגשמים", "אגב", "דמטניף", "מקרי", "ונחית", "אבל", "בימות", "החמה", "לא", "צריכא"]
def paragraph8 : List String := ["אלא", "הילוך", "תרי", "זימני", "למה", "לי", "אלא", "לאו", "ש\"מ", "הילוך", "על", "ידי", "הדחק", "שמיה", "הילוך", "תשמיש", "על", "ידי", "הדחק", "לא", "שמיה", "תשמיש", "ש\"מ"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev counts (walking underDifficulty : Bool) := walking || !underDifficulty

theorem textualCase (d : Nat) :
    ((words.drop 24).take 5 = ["וכמה", "הוא", "רקק", "מים", "פחות"]) ∧
    (d < 10 → d ≤ 9) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    ((words.drop 88).take 6 = ["הילוך", "על", "ידי", "הדחק", "שמיה", "הילוך"]) ∧
    (counts true true = true ∧ counts false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShallowPoolWalkedThrough
