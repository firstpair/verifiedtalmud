import VerifiedTalmud.Catalog
/-! 50a:1. The clause completes the prohibition analogy from 49b. Use equal units for the portion and one positive olive-bulk. The immediately smaller measure falls short. Use the egg-bulk alternative on 49b and assume it exceeds one olive-bulk. The disagreement includes the lower endpoint and excludes the upper. -/
namespace Talmud.ReturningFoodAtTheProhibitionThreshold
open Catalog

def words : List String := ["כאיסורו", "מה", "איסורו", "בכזית", "אף", "חזרתו", "בכזית"]

abbrev due141 (measure threshold : Nat) := threshold ≤ measure

theorem textualCase (olive : Nat) :
    ((words.drop 0).take 7 = ["כאיסורו", "מה", "איסורו", "בכזית", "אף", "חזרתו", "בכזית"]) ∧
    (0 < olive → due141 olive olive ∧ ¬ due141 (olive - 1) olive) := by
  refine ⟨by decide, ?_⟩
  unfold due141; omega

theorem consequence (olive egg n : Nat) :
    ((words.drop 1).take 6 = ["מה", "איסורו", "בכזית", "אף", "חזרתו", "בכזית"]) ∧
    (olive < egg → (due141 n olive ∧ ¬ due141 n egg ↔ olive ≤ n ∧ n < egg)) := by
  refine ⟨by decide, ?_⟩
  unfold due141; omega

end Talmud.ReturningFoodAtTheProhibitionThreshold
