import VerifiedTalmud.Catalog

namespace Talmud.DiscipleAttribution
open Catalog

/- SOURCE: Eruvin 13a:3.
MODELING: Akiva separates correcting the attribution from adopting the disciple’s ruling. -/

def report (p : Person) (teacher : Prop) (pupil : Prop) (accepted : Prop) := p=Person.akiva ∧ ¬teacher ∧ pupil ∧ accepted

theorem authorityInference (teacher : Prop) (pupil : Prop) (accepted : Prop) : report Person.akiva teacher pupil accepted → ¬(accepted → teacher) := by
  unfold report at *
  grind

theorem rejectionInference (teacher : Prop) (pupil : Prop) (accepted : Prop) : report Person.akiva teacher pupil accepted → ¬((pupil ∧ ¬teacher) → ¬accepted) := by
  unfold report at *
  grind

end Talmud.DiscipleAttribution
