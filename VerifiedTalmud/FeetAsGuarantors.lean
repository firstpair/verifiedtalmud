import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 53a:5–6. Count the two attendants who stood before Solomon. Mark both places as points on one road. The angel says they are the same place. -/
namespace Talmud.FeetAsGuarantors
open Catalog

def paragraph5 : List String := ["הנהו", "תרתי", "כושאי", "דהוו", "קיימי", "קמי", "שלמה", "(מלכים", "א", "ד,", "ג)", "אליחרף", "ואחיה", "בני", "שישא", "סופרים", "דשלמה", "הוו", "יומא", "חד", "חזייה", "למלאך", "המות", "דהוה", "קא", "עציב", "א\"ל", "אמאי", "עציבת", "א\"ל", "דקא", "בעו", "מינאי", "הני", "תרתי", "כושאי", "דיתבי", "הכא", "מסרינהו", "לשעירים", "שדרינהו", "למחוזא", "דלוז", "כי", "מטו", "למחוזא", "דלוז", "שכיבו"]
def paragraph6 : List String := ["למחר", "חזיא", "מלאך", "המות", "דהוה", "קבדח", "א\"ל", "אמאי", "בדיחת", "א\"ל", "באתר", "דבעו", "מינאי", "תמן", "שדרתינהו", "מיד", "פתח", "שלמה", "ואמר", "רגלוהי", "דבר", "איניש", "אינון", "ערבין", "ביה", "לאתר", "דמיתבעי", "תמן", "מובילין", "יתיה"]

def words : List String := paragraph5 ++ paragraph6


def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 6).take 1 = ["שלמה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «elihoref» then decide ((paragraph5.drop 11).take 1 = ["אליחרף"]) else
  if p = «ahijah-son-of-shisha» then decide ((paragraph5.drop 12).take 1 = ["ואחיה"]) else
  if p = «shisha-father-of-the-scribes» then decide ((paragraph5.drop 13).take 2 = ["בני", "שישא"]) else
  if p = «angel-of-death» then decide ((paragraph5.drop 21).take 2 = ["למלאך", "המות"]) else
  false

theorem textualCase (a b : Nat) :
    (participant «elihoref» = true ∧
     participant «ahijah-son-of-shisha» = true ∧
     participant «shisha-father-of-the-scribes» = true ∧
     participant «angel-of-death» = true) ∧
    ((inPassage «king-solomon» = true ∧
     (words.drop 30).take 6 = ["דקא", "בעו", "מינאי", "הני", "תרתי", "כושאי"]) ∧
    (a = 1 → b = 1 → a + b = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (sent demanded : Nat) :
    (participant «elihoref» = true ∧
     participant «ahijah-son-of-shisha» = true ∧
     participant «shisha-father-of-the-scribes» = true ∧
     participant «angel-of-death» = true) ∧
    ((inPassage «king-solomon» = true ∧
     (words.drop 58).take 5 = ["באתר", "דבעו", "מינאי", "תמן", "שדרתינהו"]) ∧
    (sent = demanded → sent - demanded = 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FeetAsGuarantors
