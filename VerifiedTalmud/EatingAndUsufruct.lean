import VerifiedTalmud.Catalog

namespace Talmud.EatingAndUsufruct
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 3:1:7–8.
MODELING: Represent the report in Rabbi Yohanan's name by requiring independent grounds for a benefit ban under an eating prohibition. Distinguish lack of derivation from automatic permission. -/

def independence (p : Person) (eatingBar : Prop) (useBar : Prop) (independent : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (eatingBar ∧ useBar → independent)

def inclusive (eatingBar : Prop) (useBar : Prop) := eatingBar → useBar

theorem twoDerivations (eatingBar : Prop) (useBar : Prop) (independent : Prop) : independence «rabbi-yochanan-b-napacha» eatingBar useBar independent → inclusive eatingBar useBar → eatingBar → independent := by
  unfold independence inclusive at *
  grind

theorem unsettledByEating (eatingBar : Prop) (independent : Prop) : eatingBar → (independence «rabbi-yochanan-b-napacha» eatingBar True independent ∧ independence «rabbi-yochanan-b-napacha» eatingBar False independent ↔ independent) := by
  unfold independence at *
  grind

end Talmud.EatingAndUsufruct
