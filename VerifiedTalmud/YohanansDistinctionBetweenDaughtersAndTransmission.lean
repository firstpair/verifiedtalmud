import VerifiedTalmud.Catalog
/-! 77a:4–6. Test the offspring of the specified prohibited priestly union. The daughter is included by the term offspring regardless of maternal status in this model. Assume an Israelite father in the daughter’s branch. Distinguish receiving the status from transmitting it. -/
namespace Talmud.YohanansDistinctionBetweenDaughtersAndTransmission
open Catalog

def paragraph4 : List String := ["ישראל", "שנשא", "חללה", "מנא", "הני", "מילי", "אמר", "ר'", "יוחנן", "משום", "ר'", "שמעון", "נאמר", "כאן", "(ויקרא", "כא,", "טו)", "ולא", "יחלל", "זרעו", "בעמיו", "ונאמר", "להלן", "(ויקרא", "כא,", "ד)", "לא", "יטמא", "בעל", "בעמיו", "מה", "להלן", "זכרים", "ולא", "נקבות", "אף", "כאן", "זכרים", "ולא", "נקבות"]
def paragraph5 : List String := ["אלא", "מעתה", "בתו", "של", "כ\"ג", "תישתרי", "מי", "כתיב", "בנו", "זרעו", "כתיב", "לא", "יחלל", "זרעו", "בעמיו"]
def paragraph6 : List String := ["בת", "בנו", "תישתרי", "כתיב", "לא", "יחלל", "זרעו", "מקיש", "זרעו", "לו", "מה", "הוא", "בתו", "פסולה", "אף", "בנו", "בתו", "פסולה", "בת", "בתו", "תיתסר", "אם", "כן", "גזירה", "שוה", "מאי", "אהני", "ליה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev affected (fatherTransmits _motherAffected : Bool) := fatherTransmits
abbrev nextDaughter (throughSon : Bool) := affected throughSon (!throughSon)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["ר'", "יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 2 = ["ר'", "שמעון"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 6 = ["אמר", "ר'", "יוחנן", "משום", "ר'", "שמעון"] ∧
     (words.drop 46).take 5 = ["מי", "כתיב", "בנו", "זרעו", "כתיב"]) ∧
    (affected true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 65).take 8 = ["מה", "הוא", "בתו", "פסולה", "אף", "בנו", "בתו", "פסולה"] ∧
     (words.drop 73).take 10 = ["בת", "בתו", "תיתסר", "אם", "כן", "גזירה", "שוה", "מאי", "אהני", "ליה"]) ∧
    (nextDaughter s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.YohanansDistinctionBetweenDaughtersAndTransmission
