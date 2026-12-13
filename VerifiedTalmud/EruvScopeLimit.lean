import VerifiedTalmud.Catalog

namespace Talmud.EruvScopeLimit
open Catalog

/- SOURCE: Eruvin 81b:14–16.
MODELING: Rav Yehuda restricts Shmuel's standing preference for Yehuda to acquisition of eruvin. Exclusion from the preference does not imply rejection of a partition ruling. -/

def restricted (p : Person) (acquisition : Prop) (follows : Prop) := p=«rav-yehudah-b-yechezkel» ∧ (acquisition → follows)

def expanded (acquisition : Prop) (partition : Prop) (follows : Prop) := (acquisition ∨ partition) → follows

theorem extraCommitment (acquisition : Prop) (partition : Prop) (follows : Prop) : restricted «rav-yehudah-b-yechezkel» acquisition follows ∧ ¬expanded acquisition partition follows ↔ partition ∧ ¬acquisition ∧ ¬follows := by
  unfold restricted expanded at *
  grind

theorem freedomOutsideTheRule (acquisition : Prop) : restricted «rav-yehudah-b-yechezkel» acquisition True ∧ restricted «rav-yehudah-b-yechezkel» acquisition False ↔ ¬acquisition := by
  unfold restricted at *
  grind

end Talmud.EruvScopeLimit
