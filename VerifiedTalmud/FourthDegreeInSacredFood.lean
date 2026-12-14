import VerifiedTalmud.Catalog
/-! 18b:14–16. Third degree disqualifies teruma, so sacred food reaches one degree further. The second input is the highest degree the Torah states for sacred food, three. Rav Kahana, to whom Rav Ashi speaks, is not named in the model because the catalog has several entries of that name. -/
namespace Talmud.FourthDegreeInSacredFood
open Catalog

def paragraph14 : List String := ["אמר", "ליה", "רב", "אשי", "לרב", "כהנא", "בשלמא", "ר'", "יוסי", "לא", "סבר", "לה", "כר\"ע", "דתניא", "א\"ר", "יוסי", "מניין", "לרביעי", "בקודש", "שהוא", "פסול"]
def paragraph15 : List String := ["ודין", "הוא", "ומה", "מחוסר", "כפורים", "שמותר", "בתרומה", "פסול", "בקודש", "שלישי", "שפסול", "בתרומה", "אינו", "דין", "שיעשה", "רביעי", "בקודש"]
def paragraph16 : List String := ["ולמדנו", "שלישי", "בקודש", "מן", "התורה", "ורביעי", "מקל", "וחומר"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
def sacredDegree (terumaDegree : Nat) : Nat := terumaDegree + 1
abbrev fromTorah (degree fromTorahUpTo : Nat) : Bool := decide (degree ≤ fromTorahUpTo)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["אמר", "ליה", "רב", "אשי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 15).take 3 = ["יוסי", "מניין", "לרביעי"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 30).take 8 = ["שלישי", "שפסול", "בתרומה", "אינו", "דין", "שיעשה", "רביעי", "בקודש"]) ∧
    (t = 3 → sacredDegree t = 4) := by
  refine ⟨by decide, ?_⟩
  unfold sacredDegree
  omega

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 38).take 8 = ["ולמדנו", "שלישי", "בקודש", "מן", "התורה", "ורביעי", "מקל", "וחומר"]) ∧
    (fromTorah 3 3 = true ∧ fromTorah 4 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourthDegreeInSacredFood
