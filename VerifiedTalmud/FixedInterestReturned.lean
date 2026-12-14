import VerifiedTalmud.Catalog
/-! 6b:6–7. Whether a change acquires. If it does, the original owner no longer keeps the object. Rava requires its return; Abaye does not. -/
namespace Talmud.FixedInterestReturned
open Catalog

def paragraph6 : List String := ["ואלא", "במאי", "קמיפלגי", "אביי", "ורבא", "בשינוי", "קונה"]
def paragraph7 : List String := ["ל\"א", "בהני", "שינויי", "דשנינן", "ברבית", "קצוצה", "לאביי", "לא", "מהדר", "רבית", "לרבא", "מהדר", "רבית"]

def words : List String := paragraph6 ++ paragraph7
abbrev ownerKeeps (changeAcquires : Bool) := !changeAcquires
abbrev returnsInterest (p : Person) : Bool := if p = «rava» then true else false

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 3).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 4).take 1 = ["ורבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["ואלא", "במאי", "קמיפלגי", "אביי", "ורבא", "בשינוי", "קונה"]) ∧
    (ownerKeeps c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 7 = ["לאביי", "לא", "מהדר", "רבית", "לרבא", "מהדר", "רבית"]) ∧
    (returnsInterest «rava» = true ∧ returnsInterest «abaye» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FixedInterestReturned
