import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 5a:4–5. The text offers Mar Zutra or Rav Ashi as alternatives. Exactly one is the speaker in this model. The flag records reciting Shema at bedtime. -/
namespace Talmud.BedtimeShemaSayings
open Catalog

def paragraph4 : List String := ["א\"ר", "יצחק", "כל", "הקורא", "ק\"ש", "על", "מטתו", "כאלו", "אוחז", "חרב", "של", "שתי", "פיות", "בידו", "שנאמר", "(תהלים", "קמט,", "ו)", "רוממות", "אל", "בגרונם", "וחרב", "פיפיות", "בידם", "מאי", "משמע", "אמר", "מר", "זוטרא", "ואיתימא", "רב", "אשי", "מרישא", "דענינא", "דכתיב", "(תהלים", "קמט,", "ה)", "יעלזו", "חסידים", "בכבוד", "ירננו", "על", "משכבותם", "וכתיב", "בתריה", "רוממות", "אל", "בגרונם", "וחרב", "פיפיות", "בידם."]
def paragraph5 : List String := ["ואמר", "רבי", "יצחק", "כל", "הקורא", "קריאת", "שמע", "על", "מטתו", "מזיקין", "בדילין", "הימנו", "שנאמר", "(איוב", "ה,", "ז)", "ובני", "רשף", "יגביהו", "עוף", "ואין", "עוף", "אלא", "תורה", "שנאמר", "(משלי", "כג,", "ה)", "התעיף", "עיניך", "בו", "ואיננו", "ואין", "רשף", "אלא", "מזיקין", "שנאמר", "(דברים", "לב,", "כד)", "מזי", "רעב", "ולחומי", "רשף", "וקטב", "מרירי."]

def words : List String := paragraph4 ++ paragraph5
abbrev said (z a : Bool) := z != a
abbrev distanced (recites : Bool) := recites

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 52).take 3 = ["ואמר", "רבי", "יצחק"]) else
  if p = «mar-zutra» then decide ((words.drop 28).take 1 = ["זוטרא"]) else
  if p = «rav-ashi» then decide ((words.drop 31).take 1 = ["אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «book-of-job» then decide ((paragraph5.drop 13).take 1 = ["(איוב"]) else
  if p = «reshef-berakhot» then decide ((paragraph5.drop 42).take 2 = ["ולחומי", "רשף"]) else
  if p = «ketev-meriri» then decide ((paragraph5.drop 44).take 2 = ["וקטב", "מרירי."]) else
  false

theorem textualCase (z a : Bool) :
    (participant «book-of-job» = true ∧
     participant «reshef-berakhot» = true ∧
     participant «ketev-meriri» = true) ∧
    ((inPassage «rabbi-yitzhak» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 26).take 6 = ["אמר", "מר", "זוטרא", "ואיתימא", "רב", "אשי"]) ∧
    (said z a = true ↔ (z = true ∧ a = false) ∨ (z = false ∧ a = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases z <;> cases a <;> decide

theorem consequence (r : Bool) :
    (participant «book-of-job» = true ∧
     participant «reshef-berakhot» = true ∧
     participant «ketev-meriri» = true) ∧
    ((inPassage «rabbi-yitzhak» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 61).take 3 = ["מזיקין", "בדילין", "הימנו"]) ∧
    (distanced r = false ↔ r = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BedtimeShemaSayings
