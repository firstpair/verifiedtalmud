import VerifiedTalmud.Catalog

namespace Talmud.AddressOfConcession
open Catalog

/- SOURCE: Ketubot 16a:5–6.
MODELING: Assume one referent for Joshua's concession and accept the proposed local inference conditionally. Test the alternative earlier referent. -/

def referent (p : Person) (here : Prop) (previous : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (here ↔ ¬previous)

def inference (here : Prop) (gamliel : Prop) := here → gamliel

theorem pressureOnReference (here : Prop) (previous : Prop) (gamliel : Prop) : referent «rabbi-yehoshua-b-hananyah» here previous → inference here gamliel → ¬gamliel → previous := by
  unfold referent inference at *
  grind

theorem earlierReferentLeavesRoom (here : Prop) (previous : Prop) : referent «rabbi-yehoshua-b-hananyah» here previous → previous → inference here True ∧ inference here False := by
  unfold referent inference at *
  grind

end Talmud.AddressOfConcession
