import VerifiedTalmud.Catalog

namespace Talmud.EarlierResident
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 6:7:5.
MODELING: Compare a literal building priority with Abun’s focus on the earlier resident. Treat each as a sufficient condition for preference only. -/

def literal (oldHouse : Prop) (preferred : Prop) := oldHouse → preferred

def resident (p : Person) (oldResident : Prop) (preferred : Prop) := p=«rabbi-abun-jerusalem» ∧ (oldResident → preferred)

theorem competingQualifications (oldHouse : Prop) (oldResident : Prop) (preferred : Prop) : literal oldHouse preferred ∧ ¬resident «rabbi-abun-jerusalem» oldResident preferred ↔ ¬oldHouse ∧ oldResident ∧ ¬preferred := by
  unfold literal resident at *
  grind

theorem forcedPreference (oldHouse : Prop) (oldResident : Prop) (preferred : Prop) : ¬(oldHouse ↔ oldResident) → literal oldHouse preferred → resident «rabbi-abun-jerusalem» oldResident preferred → preferred := by
  unfold literal resident at *
  grind

end Talmud.EarlierResident
