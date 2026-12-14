import VerifiedTalmud.Catalog
/-! 46b:12–13. With two couches the second reclines below the senior diner. With three he reclines above him and the third below. The flag records washing first at the final washing, as Rav Ḥiyya bar Ashi reports from Rav. -/
namespace Talmud.LastWatersOrder
open Catalog

def paragraph12 : List String := ["אמר", "רב", "ששת", "אנא", "מתניתא", "ידענא", "דתניא", "כיצד", "סדר", "הסבה", "בזמן", "שהן", "שתי", "מטות", "גדול", "מסב", "בראש", "ושני", "לו", "למטה", "הימנו", "בזמן", "שהן", "שלש", "מטות", "גדול", "מסב", "בראש", "שני", "לו", "למעלה", "הימנו", "שלישי", "לו", "למטה", "הימנו", "מים", "הראשונים", "מתחילין", "מן", "הגדול", "מים", "אחרונים", "בזמן", "שהם", "ה'", "מתחילין", "מן", "הגדול", "ובזמן", "שהם", "מאה", "מתחילין", "מן", "הקטן", "עד", "שמגיעים", "אצל", "ה'", "וחוזרין", "ומתחילין", "מן", "הגדול", "ולמקום", "שמים", "אחרונים", "חוזרין", "לשם", "ברכה", "חוזרת"]
def paragraph13 : List String := ["מסייע", "ליה", "לרב", "דא\"ר", "חייא", "בר", "אשי", "אמר", "רב", "כל", "הנוטל", "ידיו", "באחרונה", "תחלה", "הוא", "מזומן", "לברכה"]

def words : List String := paragraph12 ++ paragraph13
abbrev secondBelow (threeCouches : Bool) := !threeCouches
abbrev leadsBlessing (washedFirst : Bool) := washedFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 1 = ["ששת"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 74).take 3 = ["חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 9 = ["שתי", "מטות", "גדול", "מסב", "בראש", "ושני", "לו", "למטה", "הימנו"]) ∧
    (secondBelow c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 79).take 8 = ["כל", "הנוטל", "ידיו", "באחרונה", "תחלה", "הוא", "מזומן", "לברכה"]) ∧
    (leadsBlessing w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.LastWatersOrder
