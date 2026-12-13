import VerifiedTalmud.Catalog

namespace Talmud.RumorDuration
open Catalog

/- SOURCE: Yevamot 25a:3.
MODELING: Abaye reports a day and a half. Add the Gemara’s qualifications on interruption, fear and enemies, using half-days as the duration unit. -/

def rumorDuration (p : Person) (elapsed : Nat) (ceased : Prop) (fear : Prop) (enemies : Prop) := p=abaye ∧ (3≤elapsed ∧ (ceased → fear) ∧ ¬enemies)

theorem criterion (elapsed : Nat) (ceased : Prop) (enemies : Prop) : rumorDuration abaye elapsed ceased True enemies ∧ ¬rumorDuration abaye elapsed ceased False enemies ↔ ceased ∧ 3≤elapsed ∧ ¬enemies := by
  unfold rumorDuration at *
  grind

theorem consequence (elapsed : Nat) (ceased : Prop) (fear : Prop) (enemies : Prop) : ¬rumorDuration abaye elapsed ceased fear enemies ∧ rumorDuration abaye (elapsed+1) ceased fear enemies ↔ elapsed=2 ∧ (¬ceased ∨ fear) ∧ ¬enemies := by
  unfold rumorDuration at *
  grind

end Talmud.RumorDuration
