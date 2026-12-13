import VerifiedTalmud.Catalog

namespace Talmud.JugPurificationReports
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:4:7.
MODELING: Compare the two arguments reported in Yohanan's name. Count only whether the treatment has a stated justification under each report, assuming the jug survives. -/

def heat (p : Person) (brine : Prop) (heated : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (brine ∨ heated)

def tar (p : Person) (brine : Prop) (stripped : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (brine ∨ stripped)

theorem exclusiveSupport (brine : Prop) (heated : Prop) (stripped : Prop) : ¬(heat «rabbi-yochanan-b-napacha» brine heated ↔ tar «rabbi-yochanan-b-napacha» brine stripped) ↔ ¬brine ∧ ¬(heated ↔ stripped) := by
  unfold heat tar at *
  grind

theorem jointSupport (brine : Prop) (heated : Prop) (stripped : Prop) : heat «rabbi-yochanan-b-napacha» brine heated ∧ tar «rabbi-yochanan-b-napacha» brine stripped ↔ brine ∨ (heated ∧ stripped) := by
  unfold heat tar at *
  grind

end Talmud.JugPurificationReports
