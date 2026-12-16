import VerifiedTalmud.Catalog
/-! 29a:10. Use the preceding question for the fruit names and the accompanying gloss for the measures. This reply tests valued peaches by count and apples by a kav of volume. Under the local answer, two apple lots of the same volume give the same result irrespective of count. The next paragraph revisits the reported source. -/
namespace Talmud.ThePeachAndAppleMeasures
open Catalog

def words : List String := ["הני", "חשיבי", "והני", "לא", "חשיבי"]

abbrev enough166 (important : Bool) (count volume kav : Nat) := if important then 5 ≤ count else kav ≤ volume

theorem textualCase (v k : Nat) :
    ((words.drop 0).take 5 = ["הני", "חשיבי", "והני", "לא", "חשיבי"]) ∧
    ((enough166 true 5 v k ∧ ¬ enough166 false 5 v k) ↔ v < k) := by
  refine ⟨by decide, ?_⟩
  simp [enough166]

theorem consequence (m n v k : Nat) :
    ((words.drop 2).take 3 = ["והני", "לא", "חשיבי"]) ∧
    (enough166 false m v k ↔ enough166 false n v k) := by
  refine ⟨by decide, ?_⟩
  simp [enough166]

end Talmud.ThePeachAndAppleMeasures
