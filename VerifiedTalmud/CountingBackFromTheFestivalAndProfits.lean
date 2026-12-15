import VerifiedTalmud.Catalog
/-! 7b:4–5. Use positive distances back from the festival. Zero denotes the festival itself and lies outside this comparison. Consider a transaction during the restricted period. Without a transaction no restriction on proceeds arises. Keep this explanation separate from day counting. -/
namespace Talmud.CountingBackFromTheFestivalAndProfits
open Catalog

def paragraph4 : List String := ["וחכ\"א", "לפני", "אידיהן", "אסור", "לאחר", "אידיהן", "מותר", "כו':", "חכמים", "היינו", "ת\"ק", "הן", "בלא", "אידיהן", "איכא", "בינייהו", "תנא", "קמא", "סבר", "הן", "בלא", "אידיהן", "ורבנן", "בתראי", "סברי", "הן", "ואידיהן"]
def paragraph5 : List String := ["איבעית", "אימא", "נשא", "ונתן", "איכא", "בינייהו", "תנא", "קמא", "סבר", "נשא", "ונתן", "מותר", "ורבנן", "בתראי", "סברי", "נשא", "ונתן", "אסור"]

def words : List String := paragraph4 ++ paragraph5
abbrev before (countFestival : Bool) (days : Nat) := 0 < days ∧ days + (if countFestival then 1 else 0) ≤ 3
abbrev benefit (later traded : Bool) := !(later && traded)

theorem textualCase (d : Nat) :
    ((words.drop 16).take 11 = ["תנא", "קמא", "סבר", "הן", "בלא", "אידיהן", "ורבנן", "בתראי", "סברי", "הן", "ואידיהן"]) ∧
    ((before false d ∧ ¬ before true d) ↔ d = 3) := by
  refine ⟨by decide, ?_⟩
  simp [before] <;> omega

theorem consequence (t : Bool) :
    ((words.drop 27).take 6 = ["איבעית", "אימא", "נשא", "ונתן", "איכא", "בינייהו"] ∧
     (words.drop 33).take 12 = ["תנא", "קמא", "סבר", "נשא", "ונתן", "מותר", "ורבנן", "בתראי", "סברי", "נשא", "ונתן", "אסור"]) ∧
    (benefit false t ≠ benefit true t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.CountingBackFromTheFestivalAndProfits
