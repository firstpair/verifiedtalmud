import VerifiedTalmud.Catalog
/-! 67b:17–18. The first flag marks washing on the night of immersion; the second selects Mar Zutra’s view. Rav Ḥinnana of Sura permits it. Rav Adda cites the case of the Exilarch’s wife as an objection to the permissive view. Rav Adda and the Exilarch Abba Mari are not linked: the catalog has no entry that is safely theirs. Rav Naḥman bar Yitzḥak is abbreviated in the Hebrew. -/
namespace Talmud.WashingAndImmersingAtNight
open Catalog

def paragraph17 : List String := ["איבעיא", "להו", "אשה", "מהו", "שתחוף", "בלילה", "ותטבול", "בלילה", "מר", "זוטרא", "אוסר", "ורב", "חיננא", "מסורא", "שרי"]
def paragraph18 : List String := ["א\"ל", "רב", "אדא", "[לרב", "חיננא", "מסורא]", "לאו", "הכי", "הוה", "עובדא", "בדביתהו", "דאבא", "מרי", "ריש", "גלותא", "דאיקוט", "אזל", "ר\"נ", "בר", "יצחק", "לפיוסה", "ואמרה", "ליה", "מאי", "איתיה", "השתא"]

def words : List String := paragraph17 ++ paragraph18
abbrev mayWashAndImmerse (sameNight zutraView : Bool) : Bool := !(sameNight && zutraView)

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 9).take 1 = ["זוטרא"]) else
  if p = «rav-hinnana-of-sura» then decide ((words.drop 12).take 2 = ["חיננא", "מסורא"]) else
  false

theorem textualCase (z : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-hinnana-of-sura» = true ∧
     (words.drop 8).take 7 = ["מר", "זוטרא", "אוסר", "ורב", "חיננא", "מסורא", "שרי"]) ∧
    (mayWashAndImmerse true z = !z ∧ mayWashAndImmerse false z = true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

theorem consequence  :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-hinnana-of-sura» = true ∧
     (words.drop 21).take 9 = ["לאו", "הכי", "הוה", "עובדא", "בדביתהו", "דאבא", "מרי", "ריש", "גלותא"]) ∧
    (mayWashAndImmerse true true = false ∧ mayWashAndImmerse true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WashingAndImmersingAtNight
