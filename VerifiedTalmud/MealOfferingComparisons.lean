import VerifiedTalmud.Catalog
/-! 11a:14. The first pairing links the meal offering to a sin offering. No legal consequence is asserted in this question. Among the two comparisons, excluding the sin offering leaves precisely the guilt offering. -/
namespace Talmud.MealOfferingComparisons
open Catalog

def words : List String := ["אלא", "לרבי", "אליעזר", "למאי", "הלכתא", "איתקש", "מנחה", "לחטאת", "ומנחה", "לאשם"]

inductive Offering where
  | meal | sin | guilt
def juxtaposedWithMeal : Offering → Bool
  | .sin | .guilt => true
  | .meal => false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 2 = ["לרבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 3 = ["איתקש", "מנחה", "לחטאת"]) ∧
    (juxtaposedWithMeal .sin = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Offering) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 2 = ["ומנחה", "לאשם"]) ∧
    ((juxtaposedWithMeal x = true ∧ x ≠ .sin) ↔ x = .guilt) := by
  refine ⟨by decide, ?_⟩
  cases x <;> simp [juxtaposedWithMeal]

end Talmud.MealOfferingComparisons
