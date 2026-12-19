import VerifiedTalmud.Catalog
/-! 94a:4. Yes. Conspiring witnesses. -/
namespace Talmud.ConspiringWitnessesHere
open Catalog

def words : List String := ["הכא", "נמי", "בעדי", "הזמה"]

abbrev refuted3888 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["הכא", "נמי"]) ∧
    (refuted3888 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["בעדי", "הזמה"]) ∧
    (refuted3888 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConspiringWitnessesHere
