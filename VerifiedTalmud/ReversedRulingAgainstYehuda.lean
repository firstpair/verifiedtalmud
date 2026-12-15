import VerifiedTalmud.Catalog
/-! 40a:25–26. The first flag marks an individual’s view, the second that many Sages oppose it. Where one Sage disputes many, the halakha follows the many. Rav Naḥman said the tanna had learned that the halakha follows Rabbi Yehuda and reversed it because that was difficult, and the reversal was right: the halakha does not follow the single Sage. -/
namespace Talmud.ReversedRulingAgainstYehuda
open Catalog

def paragraph25 : List String := ["תני", "תנא", "קמיה", "דרב", "נחמן", "אין", "הלכה", "כר'", "יהודה", "א\"ל", "אלא", "כמאן", "כרבנן", "פשיטא", "יחיד", "ורבים", "הלכה", "כרבים"]
def paragraph26 : List String := ["א\"ל", "אסמייה", "א\"ל", "לא", "את", "הלכה", "אתנייך", "ומוקשה", "הוא", "דאקשי", "לך", "ואפכת", "ולמאי", "דאפכת", "שפיר", "אפכת:"]

def words : List String := paragraph25 ++ paragraph26
abbrev halakhaWithView (individualView opposedByMany : Bool) : Bool := !(individualView && opposedByMany)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 3 = ["קמיה", "דרב", "נחמן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["כר'", "יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 4 = ["יחיד", "ורבים", "הלכה", "כרבים"]) ∧
    (halakhaWithView true true = false ∧ halakhaWithView false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 5 = ["ומוקשה", "הוא", "דאקשי", "לך", "ואפכת"]) ∧
    (halakhaWithView true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReversedRulingAgainstYehuda
