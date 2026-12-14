import VerifiedTalmud.Catalog
/-! 134b:13–15. The husband and another witness combine to have the adulterer executed, but not the wife. The first flag marks testimony against the man, the second that the husband is one of the witnesses. Rav Mari and Rav Zevid disagree about dividing a single statement. A statement may be divided between two bodies, the man and the woman, but not within one body, the woman who is divorced from now but not retroactively. -/
namespace Talmud.DividingOneBodyNotTwo
open Catalog

def paragraph13 : List String := ["מי", "פלגינן", "דבורא", "או", "לא", "פלגינן", "דבורא", "רב", "מארי", "ורב", "זביד", "חד", "אמר", "פלגינן", "וחד", "אמר", "לא", "פלגינן"]
def paragraph14 : List String := ["מאי", "שנא", "מדרבא", "דאמר", "רבא", "איש", "פלוני", "בא", "על", "אשתי", "הוא", "ואחר", "מצטרפין", "להורגו", "להורגו", "ולא", "להורגה"]
def paragraph15 : List String := ["בתרי", "גופי", "פלגינן", "בחד", "גופא", "לא", "פלגינן"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev counts (againstAdulterer : Bool) (husbandWitness : Bool) : Bool := againstAdulterer || !husbandWitness
abbrev splitAllowed (bodies : Nat) : Bool := decide (bodies ≥ 2)

def inPassage (p : Person) : Bool :=
  if p = «rav-mari» then decide ((words.drop 7).take 2 = ["רב", "מארי"]) else
  if p = «rav-zevid» then decide ((words.drop 9).take 2 = ["ורב", "זביד"]) else
  if p = «rava» then decide ((words.drop 21).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-mari» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     (words.drop 28).take 7 = ["הוא", "ואחר", "מצטרפין", "להורגו", "להורגו", "ולא", "להורגה"]) ∧
    (counts true h = true ∧ counts false true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rav-mari» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     (words.drop 35).take 7 = ["בתרי", "גופי", "פלגינן", "בחד", "גופא", "לא", "פלגינן"]) ∧
    (splitAllowed 2 = true ∧ splitAllowed 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DividingOneBodyNotTwo
