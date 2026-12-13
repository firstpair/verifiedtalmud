import VerifiedTalmud.Catalog

namespace Talmud.TurnedFaces
open Catalog

/- SOURCE: Yoma 73a:13.
MODELING: Treat the two accounts as competing identifications of the sole speaker. Ami and Asi denote turning away. No inference about the correctness of the teaching is assumed. -/

def first (p : Person) (abbahu : Prop) (hiya : Prop) (ami : Prop) (asi : Prop) := p=«rabbi-abahu» ∧ abbahu ∧ ¬hiya ∧ ami ∧ asi

def other (p : Person) (abbahu : Prop) (hiya : Prop) (ami : Prop) (asi : Prop) := p=«rabbi-chiyya-b-abba» ∧ hiya ∧ ¬abbahu ∧ ami ∧ asi

theorem stableTestimony (abbahu : Prop) (hiya : Prop) (ami : Prop) (asi : Prop) : first «rabbi-abahu» abbahu hiya ami asi ∨ other «rabbi-chiyya-b-abba» abbahu hiya ami asi → ami ∧ asi ∧ (abbahu ↔ ¬hiya) := by
  unfold first other at *
  grind

theorem jointAttribution (abbahu : Prop) (hiya : Prop) (ami : Prop) (asi : Prop) : abbahu ∧ hiya → ¬(first «rabbi-abahu» abbahu hiya ami asi ∨ other «rabbi-chiyya-b-abba» abbahu hiya ami asi) := by
  unfold first other at *
  grind

end Talmud.TurnedFaces
