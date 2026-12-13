import VerifiedTalmud.Catalog

namespace Talmud.PriorStateInference
open Catalog

/- SOURCE: Chullin 54a:6–8.
MODELING: Formalize the chronological inference only. Rav Nahman's qualification limits the incompatibility used by Reish Lakish. An exceptional case removes this inference without proving the earlier state. -/

def universal (p : Person) (earlier : Prop) (observed : Prop) := p=«rabbi-shimon-b-lakish» ∧ (earlier → ¬observed)

def qualified (p : Person) (earlier : Prop) (observed : Prop) (exceptional : Prop) := p=«rav-nachman-b-yaakov» ∧ (¬exceptional → earlier → ¬observed)

theorem recoveringTheRestriction (earlier : Prop) (observed : Prop) (exceptional : Prop) : qualified «rav-nachman-b-yaakov» earlier observed exceptional → observed → earlier → exceptional ∧ ¬universal «rabbi-shimon-b-lakish» earlier observed := by
  unfold universal qualified at *
  grind

theorem noDifferenceInOrdinaryCases (earlier : Prop) (observed : Prop) (exceptional : Prop) : ¬(universal «rabbi-shimon-b-lakish» earlier observed ↔ qualified «rav-nachman-b-yaakov» earlier observed exceptional) ↔ exceptional ∧ earlier ∧ observed := by
  unfold universal qualified at *
  grind

end Talmud.PriorStateInference
