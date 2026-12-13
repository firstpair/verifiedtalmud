import VerifiedTalmud.Catalog

namespace Talmud.PrayerInnovation
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 4:6:4.
MODELING: Assume the quoted brief formula satisfies Rav’s demand for novelty. Samuel does not require novelty. Suitable represents all other conditions. -/

def required (p : Person) (suitable : Prop) (added : Prop) (minimal : Prop) := p=rav ∧ suitable ∧ (added ∨ minimal)

def optionalCase (p : Person) (suitable : Prop) := p=«shmuel-(amora)» ∧ suitable

theorem omission (suitable : Prop) (added : Prop) (minimal : Prop) : optionalCase «shmuel-(amora)» suitable ∧ ¬required rav suitable added minimal ↔ suitable ∧ ¬added ∧ ¬minimal := by
  unfold required optionalCase at *
  grind

theorem minimalRepair (suitable : Prop) (added : Prop) : ¬required rav suitable added False ∧ required rav suitable added True ↔ suitable ∧ ¬added := by
  unfold required at *
  grind

end Talmud.PrayerInnovation
