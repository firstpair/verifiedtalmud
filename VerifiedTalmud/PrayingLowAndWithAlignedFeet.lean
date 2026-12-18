import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 10b:26–28. Rabbi Yosei son of Rabbi Ḥanina says in the name of Rabbi Eliezer ben Yaakov (left unnamed, as the catalog has two identical entries): not in a high place but in a low one, “out of the depths I called You.” The flag marks a high place. He adds in the same name: one who prays must align his feet, “and their feet were a straight foot.” The first flag marks aligned feet, the second prayer. -/
namespace Talmud.PrayingLowAndWithAlignedFeet
open Catalog

def paragraph26 : List String := ["וא\"ר", "יוסי", "בר'", "חנינא", "משום", "ראב\"י", "אל", "יעמוד", "אדם", "במקום", "גבוה", "ויתפלל", "אלא", "במקום", "נמוך", "ויתפלל", "שנא'", "(תהלים", "קל,", "א)", "ממעמקים", "קראתיך", "ה'"]
def paragraph27 : List String := ["תניא", "נמי", "הכי", "לא", "יעמוד", "אדם", "לא", "על", "גבי", "כסא", "ולא", "ע\"ג", "שרפרף", "ולא", "במקום", "גבוה", "ויתפלל", "אלא", "במקום", "נמוך", "ויתפלל", "לפי", "שאין", "גבהות", "לפני", "המקום", "שנאמר", "ממעמקים", "קראתיך", "ה'", "וכתיב", "(תהלים", "קב,", "א)", "תפלה", "לעני", "כי", "יעטוף."]
def paragraph28 : List String := ["וא\"ר", "יוסי", "בר'", "חנינא", "משום", "ראב\"י", "המתפלל", "צריך", "שיכוין", "את", "רגליו", "שנא'", "(יחזקאל", "א,", "ז)", "ורגליהם", "רגל", "ישרה"]

def words : List String := paragraph26 ++ paragraph27 ++ paragraph28
abbrev placeOk (p : Person) (high : Bool) : Bool := decide (p = «rabbi-yose-b-chanina») && !high
abbrev feetOk (aligned : Bool) (praying : Bool) : Bool := !praying || aligned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 1).take 3 = ["יוסי", "בר'", "חנינא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-berakhot» then decide ((paragraph26.drop 5).take 1 = ["ראב\"י"]) else
  if p = «ezekiel» then decide ((paragraph28.drop 12).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase (h : Bool) :
    (participant «eliezer-ben-yaakov-berakhot» = true ∧
     participant «ezekiel» = true) ∧
    ((inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 6).take 10 = ["אל", "יעמוד", "אדם", "במקום", "גבוה", "ויתפלל", "אלא", "במקום", "נמוך", "ויתפלל"]) ∧
    (placeOk «rabbi-yose-b-chanina» h = !h)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a : Bool) :
    (participant «eliezer-ben-yaakov-berakhot» = true ∧
     participant «ezekiel» = true) ∧
    ((inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 67).take 5 = ["המתפלל", "צריך", "שיכוין", "את", "רגליו"]) ∧
    (feetOk a true = a ∧ feetOk a false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PrayingLowAndWithAlignedFeet
