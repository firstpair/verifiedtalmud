import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 63a:20–21. A true flag marks one who rules in his teacher’s presence. Count the statement in Rabbi Yoḥanan’s name and Ze’iri’s in Rabbi Ḥanina’s name. Rabbi Ḥanina is taken as bar Ḥama. -/
namespace Talmud.RulingBeforeOnesTeacher
open Catalog

def paragraph20 : List String := ["אמר", "ר'", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "כל", "המורה", "הלכה", "בפני", "רבו", "ראוי", "להכישו", "נחש", "שנאמר", "(איוב", "לב,", "ו)", "ויען", "אליהוא", "בן", "ברכאל", "הבוזי", "ויאמר", "צעיר", "אני", "לימים", "וגו'", "על", "כן", "זחלתי", "וכתיב", "(דברים", "לב,", "כד)", "עם", "חמת", "זוחלי", "עפר"]
def paragraph21 : List String := ["זעירי", "אמר", "רבי", "חנינא", "נקרא", "חוטא", "שנאמר", "(תהלים", "קיט,", "יא)", "בלבי", "צפנתי", "אמרתך", "למען", "לא", "אחטא", "לך"]

def words : List String := paragraph20 ++ paragraph21
abbrev censures (ruledBeforeTeacher : Bool) : Nat := if ruledBeforeTeacher then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רבי", "יוחנן"]) else
  if p = «elihu» then decide ((words.drop 21).take 1 = ["אליהוא"]) else
  if p = «zeiri» then decide ((words.drop 41).take 1 = ["זעירי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 43).take 2 = ["רבי", "חנינא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «book-of-job» then decide ((paragraph20.drop 17).take 1 = ["(איוב"]) else
  if p = «barachel-the-buzite» then decide ((paragraph20.drop 23).take 2 = ["ברכאל", "הבוזי"]) else
  false

theorem textualCase (r : Bool) :
    (participant «book-of-job» = true ∧
     participant «barachel-the-buzite» = true) ∧
    ((inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «elihu» = true ∧
     inPassage «zeiri» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 8).take 8 = ["כל", "המורה", "הלכה", "בפני", "רבו", "ראוי", "להכישו", "נחש"]) ∧
    (0 < censures r ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (participant «book-of-job» = true ∧
     participant «barachel-the-buzite» = true) ∧
    ((inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «elihu» = true ∧
     inPassage «zeiri» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 45).take 2 = ["נקרא", "חוטא"]) ∧
    (censures r = 2 ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RulingBeforeOnesTeacher
