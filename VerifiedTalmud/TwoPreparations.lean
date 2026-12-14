import VerifiedTalmud.Catalog

namespace Talmud.TwoPreparations
open Catalog

/- SOURCE: Niddah 51a:4–5.
MODELING: Model the suggested answer distinguishing liquid preparation from contact with an impure source. Assume intent and hold other conditions fixed. No final ruling. -/

def answer (requiresWater : Prop) (requiresContact : Prop) := requiresWater ∧ ¬requiresContact

def ready (requiresWater : Prop) (requiresContact : Prop) (water : Prop) (contact : Prop) := (requiresWater → water) ∧ (requiresContact → contact)

theorem independentOfContact (requiresWater : Prop) (requiresContact : Prop) (water : Prop) (contact : Prop) : answer requiresWater requiresContact → (ready requiresWater requiresContact water contact ↔ water) := by
  unfold answer ready at *
  grind

theorem whichChangeHelps (requiresWater : Prop) (requiresContact : Prop) (water : Prop) : answer requiresWater requiresContact → ¬water → ¬ready requiresWater requiresContact water True ∧ ready requiresWater requiresContact True False := by
  unfold answer ready at *
  grind

end Talmud.TwoPreparations
