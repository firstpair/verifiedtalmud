import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 77b:12–13. Out of a hundred births, a minority m resembles another species; the rest are born of their own kind. Half of the births of their own kind are female; joined with the minority that resembles another species, they outnumber the males that would be firstborn. -/
namespace Talmud.MajorityOfBirthsAndTheResemblingMinority
open Catalog

def paragraph12 : List String := ["המבכרת", "שהפילה", "[וכו]:", "מאי", "טעמא", "אמר", "רב", "איקא", "בריה", "דרב", "אמי", "רוב", "בהמות", "יולדות", "דבר", "הקדוש", "בבכורה", "ומיעוט", "בהמות", "דבר", "שאינו", "קדוש", "בבכורה", "ומאי", "ניהו", "נדמה"]
def paragraph13 : List String := ["וכל", "היולדות", "יולדות", "מחצה", "זכרים", "ומחצה", "נקבות", "סמוך", "מיעוטא", "דנדמה", "למחצה", "דנקבות", "והוו", "להו", "זכרים", "מיעוטא:"]

def words : List String := paragraph12 ++ paragraph13


def inPassage (p : Person) : Bool :=
  if p = «rav-ika-b-rav-ami» then decide ((words.drop 6).take 5 = ["רב", "איקא", "בריה", "דרב", "אמי"]) else
  false

theorem textualCase (m : Nat) :
    (inPassage «rav-ika-b-rav-ami» = true ∧
     (words.drop 11).take 6 = ["רוב", "בהמות", "יולדות", "דבר", "הקדוש", "בבכורה"]) ∧
    (m < 50 → 100 - m > 50) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Nat) :
    (inPassage «rav-ika-b-rav-ami» = true ∧
     (words.drop 26).take 7 = ["וכל", "היולדות", "יולדות", "מחצה", "זכרים", "ומחצה", "נקבות"]) ∧
    (0 < m → m < 100 → m + (100 - m) / 2 > (100 - m) / 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MajorityOfBirthsAndTheResemblingMinority
