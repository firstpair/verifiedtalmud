import VerifiedTalmud.Catalog

namespace Talmud.SacredMeaningBridge
open Catalog

/- SOURCE: Sanhedrin 66a:24–26.
MODELING: Compare Ishmael's civil starting point with Akiva's sacred starting point. Treat the proposed derivations as directional and keep the Gemara's objection to reversing the inference distinct. -/

def forward (p : Person) (sacred : Prop) (civil : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (civil → sacred)

def backward (p : Person) (sacred : Prop) (civil : Prop) := p=Person.akiva ∧ (sacred → civil)

theorem challengingTheConverse (sacred : Prop) (civil : Prop) : forward «rabbi-yishmael-b-elisha» sacred civil ∧ ¬backward Person.akiva sacred civil ↔ sacred ∧ ¬civil := by
  unfold forward backward at *
  grind

theorem sharedReach (sacred : Prop) (civil : Prop) : forward «rabbi-yishmael-b-elisha» sacred civil ∧ backward Person.akiva sacred civil ↔ (sacred ↔ civil) := by
  unfold forward backward at *
  grind

end Talmud.SacredMeaningBridge
