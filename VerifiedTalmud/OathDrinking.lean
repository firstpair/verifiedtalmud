import VerifiedTalmud.Catalog

namespace Talmud.OathDrinking
open Catalog

/- SOURCE: Shevuot 22b:16–17.
MODELING: Track Shmuel's inclusion of drinking under an oath against eating. Limit to this oath, with other liability conditions fixed. -/

def literal (vowed : Prop) (ate : Prop) := vowed ∧ ate

def inclusive (p : Person) (vowed : Prop) (ate : Prop) (drank : Prop) := p=«shmuel-(amora)» ∧ vowed ∧ (ate ∨ drank)

theorem disputedAct (vowed : Prop) (ate : Prop) (drank : Prop) : inclusive «shmuel-(amora)» vowed ate drank ∧ ¬literal vowed ate ↔ vowed ∧ drank ∧ ¬ate := by
  unfold literal inclusive at *
  grind

theorem negativeEvidence (vowed : Prop) (ate : Prop) (drank : Prop) : vowed → (¬inclusive «shmuel-(amora)» vowed ate drank ↔ ¬ate ∧ ¬drank) := by
  unfold inclusive at *
  grind

end Talmud.OathDrinking
