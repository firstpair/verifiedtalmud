import VerifiedTalmud.Catalog
/-! 44a:7–8. Begin with inclusion under impurity. The first analogy uses profanation and the second uses iniquity. Set the second link open to examine the first alone. Track only this chain of derivation. A break at the second link leaves the derivation for leftovers intact if the item and first link qualify. -/
namespace Talmud.IncludingTheLogOfOilByTwoAnalogies
open Catalog

def paragraph7 : List String := ["מנין", "לרבות", "העופות", "והמנחות", "עד", "שאני", "מרבה", "לוג", "שמן", "של", "מצורע", "תלמוד", "לומר", "(ויקרא", "כב,", "ב)", "אשר", "הם", "מקדישים", "לי"]
def paragraph8 : List String := ["ואתי", "נותר", "חילול", "חילול", "מטומאה", "ואתי", "פיגול", "עון", "עון", "מנותר."]

def words : List String := paragraph7 ++ paragraph8
abbrev chain1947 (included profanation iniquity : Bool) := included && profanation && iniquity

theorem textualCase (i p : Bool) :
    ((words.drop 7).take 4 = ["לוג", "שמן", "של", "מצורע"] ∧
     (words.drop 16).take 4 = ["אשר", "הם", "מקדישים", "לי"] ∧
     (words.drop 20).take 5 = ["ואתי", "נותר", "חילול", "חילול", "מטומאה"]) ∧
    (chain1947 i p true = true ↔ i = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

theorem consequence (i p q : Bool) :
    ((words.drop 20).take 10 = ["ואתי", "נותר", "חילול", "חילול", "מטומאה", "ואתי", "פיגול", "עון", "עון", "מנותר."]) ∧
    (chain1947 i p true ≠ chain1947 i p q ↔ i = true ∧ p = true ∧ q = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> cases q <;> decide

end Talmud.IncludingTheLogOfOilByTwoAnalogies
