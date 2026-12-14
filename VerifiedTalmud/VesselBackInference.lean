import VerifiedTalmud.Catalog

namespace Talmud.VesselBackInference
open Catalog

/- SOURCE: Niddah 7b:13–14.
MODELING: Liquid is transmission to ordinary liquid and food is disqualification of teruma food by the vessel exterior. ImmersedFood is the comparator result for the person awaiting evening. -/

def eliez (p : Person) (liquid : Prop) (food : Prop) := p=Person.eliezer ∧ liquid ∧ ¬food

def bridge (p : Person) (liquid : Prop) (food : Prop) (immersedFood : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (liquid → immersedFood → food)

theorem whyTheComparisonFails (liquid : Prop) (food : Prop) (immersedFood : Prop) : immersedFood → eliez Person.eliezer liquid food → ¬bridge «rabbi-yehoshua-b-hananyah» liquid food immersedFood := by
  unfold eliez bridge at *
  grind

theorem exactExtraPremise (liquid : Prop) (food : Prop) (immersedFood : Prop) : liquid → immersedFood → (bridge «rabbi-yehoshua-b-hananyah» liquid food immersedFood ↔ food) := by
  unfold bridge at *
  grind

end Talmud.VesselBackInference
