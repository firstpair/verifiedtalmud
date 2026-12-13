import VerifiedTalmud.Catalog

namespace Talmud.LeavenTimingObjection
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 5:4:2.
MODELING: Test Samuel bar Isaac's inference to validity against the two possible qualifications offered in reply. Valid denotes the disputed original case. A qualification blocks transfer rather than proving invalidity. -/

def general (p : Person) (laterLiability : Prop) (valid : Prop) := p=«rabbi-shmuel-b-yitzhak» ∧ (laterLiability → valid)

def qualified (laterLiability : Prop) (valid : Prop) (intervening : Prop) (differentActor : Prop) := laterLiability ∧ ¬intervening ∧ ¬differentActor → valid

theorem whereACounterexampleFits (laterLiability : Prop) (valid : Prop) (intervening : Prop) (differentActor : Prop) : qualified laterLiability valid intervening differentActor ∧ ¬general «rabbi-shmuel-b-yitzhak» laterLiability valid ↔ laterLiability ∧ ¬valid ∧ (intervening ∨ differentActor) := by
  unfold general qualified at *
  grind

theorem controllingTime (laterLiability : Prop) (valid : Prop) (intervening : Prop) (differentActor : Prop) : ¬intervening → qualified laterLiability valid intervening differentActor → ¬general «rabbi-shmuel-b-yitzhak» laterLiability valid → differentActor := by
  unfold general qualified at *
  grind

end Talmud.LeavenTimingObjection
