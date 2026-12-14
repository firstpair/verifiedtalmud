import VerifiedTalmud.Catalog
/-! 85b:6. A true flag means the master wrote the document called ono. Rabban Shimon ben Gamliel qualifies the baraita that Rav Ḥanin, or Rav Ḥanin of Meḥoza, cites to Rav Ashi. The slave goes free in both cases. The flag affects only the further requirement. -/
namespace Talmud.OnoDeedAsManumission
open Catalog

def words : List String := ["א\"ל", "רב", "חנין", "לרב", "אשי", "ואמרי", "לה", "רב", "חנין", "מחוזנאה", "לרב", "אשי", "ת\"ש", "דתניא", "המוכר", "עבדו", "לעובד", "כוכבים", "יצא", "לחירות", "וצריך", "גט", "שחרור", "מרבו", "ראשון", "אמר", "רבן", "שמעון", "בן", "גמליאל", "בד\"א", "שלא", "כתב", "עליו", "אונו", "אבל", "כתב", "עליו", "אונו", "זהו", "שחרורו"]

abbrev needsDeed (wroteOno : Bool) := !wroteOno

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 4).take 1 = ["אשי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 27).take 3 = ["שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 35).take 6 = ["אבל", "כתב", "עליו", "אונו", "זהו", "שחרורו"]) ∧
    (needsDeed w = false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 18).take 7 = ["יצא", "לחירות", "וצריך", "גט", "שחרור", "מרבו", "ראשון"]) ∧
    (needsDeed a ≠ needsDeed b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.OnoDeedAsManumission
