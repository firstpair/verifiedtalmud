import VerifiedTalmud.Catalog
/-! 6b:24–27. Grades: 3 best land, 2 intermediate. Rabbi Akiva reads the verse as giving the injured party the best land, above an ordinary creditor. Someone who pledges a maneh to the Temple upkeep: the treasurer collects from the best land, a fortiori from the injured party’s right. The Gemara then asks why it should be more than a creditor. -/
namespace Talmud.BestLandForInjuredAndTemple
open Catalog

def paragraph24 : List String := ["ר'", "עקיבא", "אומר", "לא", "בא", "הכתוב", "אלא", "לגבות", "לניזקין", "מן", "העידית", "וקל", "וחומר", "להקדש", "מאי", "קל", "וחומר", "להקדש"]
def paragraph25 : List String := ["אילימא", "דנגח", "תורא", "דידן", "לתורא", "דהקדש", "(שמות", "כא,", "לה)", "שור", "רעהו", "אמר", "רחמנא", "ולא", "שור", "של", "הקדש"]
def paragraph26 : List String := ["אלא", "לאומר", "הרי", "עלי", "מנה", "לבדק", "הבית", "דאתי", "גזבר", "ושקיל", "מעידית"]
def paragraph27 : List String := ["לא", "יהא", "אלא", "בעל", "חוב"]

def words : List String := paragraph24 ++ paragraph25 ++ paragraph26 ++ paragraph27
abbrev landGrade (injured consecrated : Bool) : Nat := if injured || consecrated then 3 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 3 = ["ר'", "עקיבא", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 11 = ["ר'", "עקיבא", "אומר", "לא", "בא", "הכתוב", "אלא", "לגבות", "לניזקין", "מן", "העידית"]) ∧
    (landGrade true false = 3 ∧ landGrade false false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 35).take 11 = ["אלא", "לאומר", "הרי", "עלי", "מנה", "לבדק", "הבית", "דאתי", "גזבר", "ושקיל", "מעידית"]) ∧
    (landGrade false true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BestLandForInjuredAndTemple
