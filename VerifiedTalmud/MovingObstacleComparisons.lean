import VerifiedTalmud.Catalog
/-! 6a:12-19. Rava’s rolling obstacle. Compare the two objections to deriving the case from a single precedent. -/
namespace Talmud.MovingObstacleComparisons
open Catalog

inductive Source where | pit | ox deriving DecidableEq
def answers (p : Person) (needMovementReply : Bool) (s : Source) :=
  p = «rava» ∧ s = if needMovementReply then .pit else .ox

theorem pair  :
    answers «rava» false .ox ∧ answers «rava» true .pit := by exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem needBoth  :
    ¬ ∃ s, answers «rava» false s ∧ answers «rava» true s := by
  rintro ⟨s, ⟨_, a⟩, ⟨_, b⟩⟩
  cases s <;> contradiction

end Talmud.MovingObstacleComparisons
