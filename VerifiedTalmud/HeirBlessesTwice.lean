import VerifiedTalmud.Catalog
/-! 59b:15–16. Count the blessing of the true Judge and the blessing of Him who is good and does good. It is said when companions drink with him. Rabbi Yosef bar Abba, who reports the ruling, is not identified here. -/
namespace Talmud.HeirBlessesTwice
open Catalog

def paragraph15 : List String := ["ת\"ש", "מת", "אביו", "והוא", "יורשו", "בתחלה", "אומר", "ברוך", "דיין", "האמת", "ולבסוף", "הוא", "אומר", "ברוך", "הטוב", "והמטיב", "התם", "נמי", "דאיכא", "אחי", "דקא", "ירתי", "בהדיה"]
def paragraph16 : List String := ["ת\"ש", "שינוי", "יין", "א\"צ", "לברך", "שינוי", "מקום", "צריך", "לברך", "וא\"ר", "יוסף", "בר", "אבא", "א\"ר", "יוחנן", "אע\"פ", "שאמרו", "שינוי", "יין", "א\"צ", "לברך", "אבל", "אומר", "ברוך", "הטוב", "והמטיב", "התם", "נמי", "דאיכא", "בני", "חבורה", "דשתו", "בהדיה:"]

def words : List String := paragraph15 ++ paragraph16
abbrev goodAndDoesGood (benefit sharedWithOthers : Bool) := benefit && sharedWithOthers

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 37).take 1 = ["יוחנן"]) else
  false

theorem textualCase (first last : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 11 = ["בתחלה", "אומר", "ברוך", "דיין", "האמת", "ולבסוף", "הוא", "אומר", "ברוך", "הטוב", "והמטיב"]) ∧
    (first = 1 → last = 1 → first + last = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 49).take 7 = ["התם", "נמי", "דאיכא", "בני", "חבורה", "דשתו", "בהדיה:"]) ∧
    (goodAndDoesGood true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HeirBlessesTwice
