import VerifiedTalmud.Catalog

namespace Talmud.RelativeTestimony
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 3:4:3.
MODELING: Separate the admission reading for the explicit acceptance formula from Yose ben Hanina's denial that a relative can give testimony. The issue is logical compatibility only. -/

def interpretation (p : Person) (accepts : Prop) (admission : Prop) := p=«rabbi-chiyya-b-abba» ∧ (accepts → admission)

def bar (p : Person) (witness : Prop) := p=«rabbi-yose-b-chanina» ∧ ¬witness

theorem distinctGrounds (accepts : Prop) (admission : Prop) (witness : Prop) : interpretation «rabbi-chiyya-b-abba» accepts admission → bar «rabbi-yose-b-chanina» witness → accepts → admission ∧ ¬witness := by
  unfold interpretation bar at *
  grind

theorem costOfConflation (accepts : Prop) (admission : Prop) (witness : Prop) : interpretation «rabbi-chiyya-b-abba» accepts admission → bar «rabbi-yose-b-chanina» witness → (admission → witness) → ¬accepts := by
  unfold interpretation bar at *
  grind

end Talmud.RelativeTestimony
