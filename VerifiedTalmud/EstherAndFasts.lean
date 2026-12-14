import VerifiedTalmud.Catalog

namespace Talmud.EstherAndFasts
open Catalog

/- SOURCE: Megillah 16b:16.
MODELING: Flags indicate credit in confirming Purim. Contrast the proposed exclusive reading and Yohanan's joint attribution. No premise about independent causal sufficiency. -/

def joint (p : Person) (decree : Prop) (fasts : Prop) := p=«rabbi-yochanan-b-napacha» ∧ decree ∧ fasts

def alone (decree : Prop) (fasts : Prop) := decree ∧ ¬fasts

theorem commonAttribution (decree : Prop) (fasts : Prop) : (joint «rabbi-yochanan-b-napacha» decree fasts ∨ alone decree fasts) ↔ decree := by
  unfold joint alone at *
  grind

theorem effectOfJoiningVerses (decree : Prop) : ¬(joint «rabbi-yochanan-b-napacha» decree True ↔ joint «rabbi-yochanan-b-napacha» decree False) ↔ decree := by
  unfold joint at *
  grind

end Talmud.EstherAndFasts
