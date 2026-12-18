import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 29a:21–24. Count marked births within the class of births exempting the next offspring. Construct a family of populations with one exception. No posterior probability or definitive firstborn status is inferred. -/
namespace Talmud.MissingDischargeAndFirstbornDoubt
open Catalog

def paragraph21 : List String := ["ת\"ש", "בהמה", "שיצאה", "מלאה", "ובאה", "ריקנית", "הבא", "אחריו", "בכור", "מספק"]
def paragraph22 : List String := ["ואמאי", "הלך", "אחר", "רוב", "בהמות", "ורוב", "בהמות", "ולד", "מעליא", "ילדן", "והאי", "פשוט", "הוא"]
def paragraph23 : List String := ["אמר", "רבינא", "משום", "דאיכא", "למימר", "רוב", "בהמות", "יולדות", "דבר", "הפוטר", "מבכורה", "ומעוטן", "יולדות", "דבר", "שאינו", "פוטר", "מבכורה", "וכל", "היולדות", "מטנפות", "וזו", "הואיל", "ולא", "טנפה", "אתרע", "לה", "רובא"]
def paragraph24 : List String := ["אי", "כל", "היולדות", "מטנפות", "הא", "מדלא", "מטנפה", "בכור", "מעליא", "הוא", "אלא", "אימא", "רוב", "יולדות", "מטנפות", "וזו", "הואיל", "ולא", "טנפה", "אתרע", "לה", "רובא"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
abbrev majorityMarked (marked total : Nat) := marked ≤ total ∧ total < 2*marked
abbrev unmarked (marked total : Nat) := total - marked


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((paragraph23.drop 0).take 2 = ["אמר", "רבינא"]) else
  false

theorem textualCase (m n : Nat) :
    (participant «ravina-unspecified» = true) ∧
    (((words.drop 40).take 3 = ["וכל", "היולדות", "מטנפות"] ∧
     (words.drop 50).take 10 = ["אי", "כל", "היולדות", "מטנפות", "הא", "מדלא", "מטנפה", "בכור", "מעליא", "הוא"]) ∧
    (m ≤ n → (unmarked m n = 0 ↔ m = n))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold unmarked
  omega

theorem consequence (n : Nat) :
    (participant «ravina-unspecified» = true) ∧
    (((words.drop 60).take 12 = ["אלא", "אימא", "רוב", "יולדות", "מטנפות", "וזו", "הואיל", "ולא", "טנפה", "אתרע", "לה", "רובא"]) ∧
    (2 ≤ n → majorityMarked n (n+1) ∧ unmarked n (n+1) = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold majorityMarked unmarked
  omega

end Talmud.MissingDischargeAndFirstbornDoubt
