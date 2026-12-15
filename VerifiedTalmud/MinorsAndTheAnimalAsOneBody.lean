import VerifiedTalmud.Catalog
/-! 17a:23–24. The first flag marks separate bodies, the second many menstrual outcomes. Minors have no menstrual outcomes yet one is liable for each, which they answer by noting minors are separate bodies. An animal is a single body, yet one is liable for each act; they answer that the animal is like a menstruating woman. Seven acts then bring seven offerings. -/
namespace Talmud.MinorsAndTheAnimalAsOneBody
open Catalog

def paragraph23 : List String := ["אמרו", "לו", "הבא", "על", "הקטנות", "יוכיח", "שאין", "בה", "תוצאות", "הרבה", "לחטאות", "הרבה", "וחייב", "על", "כל", "אחת", "ואחת"]
def paragraph24 : List String := ["אמרו", "לו", "לא", "אם", "אמרת", "בקטנות", "שכן", "גופין", "מוחלקין", "אמרו", "לו", "הבא", "על", "הבהמה", "יוכיח", "שאין", "גופין", "מוחלקין", "וחייב", "על", "כל", "אחת", "ואחת", "אמרו", "לו", "הבהמה", "כנדה:"]

def words : List String := paragraph23 ++ paragraph24
abbrev liableEach (separateBodies manyOutcomes : Bool) : Bool := separateBodies || manyOutcomes
abbrev offerings (eachLiable : Bool) (acts : Nat) : Nat := if eachLiable then acts else 1

theorem textualCase  :
    ((words.drop 2).take 10 = ["הבא", "על", "הקטנות", "יוכיח", "שאין", "בה", "תוצאות", "הרבה", "לחטאות", "הרבה"]) ∧
    (liableEach true false = true ∧ offerings (liableEach true false) 5 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 7 = ["הבא", "על", "הבהמה", "יוכיח", "שאין", "גופין", "מוחלקין"]) ∧
    (liableEach false true = true ∧ offerings (liableEach false true) 7 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorsAndTheAnimalAsOneBody
