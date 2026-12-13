import VerifiedTalmud.Catalog

namespace Talmud.ShekelDischarge
open Catalog

/- SOURCE: Jerusalem Talmud Shekalim 2:2:1–2.
MODELING: Compare temporal conditions only for a shekel diverted from the sender to the agent. Assume both events eventually occur in order. Eleazar assigns the later wording to Simeon. Other requirements for liability remain outside this model. -/

def later (via teacher : Person) (offering now : Nat) :=
  via = «rabbi-elazar-b-pedat» ∧ teacher = «shimon-bar-yochai» ∧ offering ≤ now

theorem gap (draw rite time : Nat) :
    draw ≤ time ∧ ¬ later «rabbi-elazar-b-pedat» «shimon-bar-yochai» rite time ↔
    draw ≤ time ∧ time < rite := by
  simp [later]

theorem observational (draw rite : Nat) :
    (∀ t, draw ≤ t ↔ later «rabbi-elazar-b-pedat» «shimon-bar-yochai» rite t) ↔ draw = rite := by
  simp only [later,true_and]
  constructor
  · intro e
    exact Nat.le_antisymm ((e rite).mpr (Nat.le_refl _)) ((e draw).mp (Nat.le_refl _))
  · rintro rfl t
    exact Iff.rfl

theorem lastDifference (draw rite : Nat) (lt : draw < rite) :
    draw ≤ rite-1 ∧ ¬ later «rabbi-elazar-b-pedat» «shimon-bar-yochai» rite (rite-1) ∧
    (∀ t, ¬ later «rabbi-elazar-b-pedat» «shimon-bar-yochai» rite t → t ≤ rite-1) := by
  simp only [later,true_and]
  refine ⟨by omega,by omega,?_⟩
  intro t h
  omega

end Talmud.ShekelDischarge
