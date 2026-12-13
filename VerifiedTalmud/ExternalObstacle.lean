import VerifiedTalmud.Catalog

namespace Talmud.ExternalObstacle
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 7:6:1–2.
MODELING: Compare the durations separately from legal effectiveness, since the following discussion suggests the duration concerns nursing wages. For a stated two-year condition model only success by performance or an interruption outside her control. The later Rabban Shimon is used. -/

def reached (p : Person) (m : Nat) := p = «rabbi-yehudah-b-ilai» ∧ 18 ≤ m
def effective (p : Person) (done external : Prop) :=
  p = «rabban-shimon-b-gamliel-(ii)» ∧ (done ∨ external)

theorem durationGap (twoYears m : Nat) :
    (reached «rabbi-yehudah-b-ilai» m ∧ ¬ twoYears ≤ m) ↔
      18 ≤ m ∧ m < twoYears := by
  simp [reached]

theorem interruption (done external : Prop) :
    (effective «rabban-shimon-b-gamliel-(ii)» done external ∧ ¬ done) ↔
    external ∧ ¬ done := by
  simp [effective]
  <;> grind

theorem cannotUseMonths (m total : Nat) (short : m < total) :
    ¬ ∃ f : Nat → Prop, ∀ external : Prop,
      f m ↔ effective «rabban-shimon-b-gamliel-(ii)» (total ≤ m) external := by
  rintro ⟨f,h⟩
  have yes := (h True).mpr ⟨rfl,Or.inr trivial⟩
  exact Nat.not_le_of_gt short (((h False).mp yes).2.resolve_right id)

end Talmud.ExternalObstacle
