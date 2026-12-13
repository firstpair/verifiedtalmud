import VerifiedTalmud.Catalog

namespace Talmud.TwoRitesNeeded
open Catalog

/- SOURCE: Berakhot 47b:12.
MODELING: Use Yohanan's two prerequisites as necessities only. Exclude additional grounds from the analysis. -/

def both (p : Person) (first : Prop) (second : Prop) (accepted : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (accepted → first ∧ second)

def one (first : Prop) (accepted : Prop) := accepted → first

theorem exposedGap (first : Prop) (second : Prop) (accepted : Prop) : one first accepted ∧ ¬both «rabbi-yochanan-b-napacha» first second accepted ↔ accepted ∧ first ∧ ¬second := by
  unfold both one at *
  grind

theorem converseUndecided (first : Prop) (second : Prop) : first → second → both «rabbi-yochanan-b-napacha» first second True ∧ both «rabbi-yochanan-b-napacha» first second False := by
  unfold both at *
  grind

end Talmud.TwoRitesNeeded
