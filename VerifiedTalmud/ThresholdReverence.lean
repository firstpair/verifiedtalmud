import VerifiedTalmud.Catalog

namespace Talmud.ThresholdReverence
open Catalog

/- SOURCE: Avodah Zarah 41b:3–5.
MODELING: Test the inference against Lakish's suggested transfer of reverence. The alternatives for avoidance are modeled exhaustively only within the objection. -/

def observation (threshold : Prop) (idol : Prop) (avoided : Prop) := avoided ↔ threshold ∨ idol

def transfer (p : Person) (threshold : Prop) (idol : Prop) := p=«rabbi-shimon-b-lakish» ∧ threshold ∧ ¬idol

theorem readingTheSign (threshold : Prop) (idol : Prop) (avoided : Prop) : observation threshold idol avoided → avoided → (¬idol ↔ transfer «rabbi-shimon-b-lakish» threshold idol) := by
  unfold observation transfer at *
  grind

theorem missingPremise (threshold : Prop) (idol : Prop) (avoided : Prop) : observation threshold idol avoided → ¬threshold → (avoided ↔ idol) := by
  unfold observation at *
  grind

end Talmud.ThresholdReverence
