import VerifiedTalmud.Catalog
/-! 9b:15. Use the division into thirds in the cited verse as a one-dimensional illustration, with cuts measured from the same origin. This is not a geographical placement of cities. Within the integer model the two interior marks are unique whenever such a division exists. -/
namespace Talmud.PreparingTheRoadAndDividingIntoThirds
open Catalog

def words : List String := ["ומכוונות", "להן", "דרכים", "מזו", "לזו", "שנאמר", "(דברים", "יט,", "ג)", "תכין", "לך", "הדרך", "ושלשת", "וגו'"]

abbrev thirds176 (extent a b : Nat) := a ≤ b ∧ b ≤ extent ∧ a = b-a ∧ b-a = extent-b

theorem textualCase (n a b : Nat) :
    ((words.drop 9).take 5 = ["תכין", "לך", "הדרך", "ושלשת", "וגו'"]) ∧
    (thirds176 (3*n) a b ↔ a = n ∧ b = 2*n) := by
  refine ⟨by decide, ?_⟩
  unfold thirds176
  omega

theorem consequence (n a b c d : Nat) :
    ((words.drop 0).take 5 = ["ומכוונות", "להן", "דרכים", "מזו", "לזו"] ∧
     (words.drop 9).take 5 = ["תכין", "לך", "הדרך", "ושלשת", "וגו'"]) ∧
    (thirds176 n a b → thirds176 n c d → a = c ∧ b = d) := by
  refine ⟨by decide, ?_⟩
  unfold thirds176
  omega

end Talmud.PreparingTheRoadAndDividingIntoThirds
