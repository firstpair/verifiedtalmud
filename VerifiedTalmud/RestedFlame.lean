import VerifiedTalmud.Catalog

namespace Talmud.RestedFlame
open Catalog

/- SOURCE: Pesachim 54a:1–4.
MODELING: Restrict attention to the two endings considered separately and the two kinds of fire. Combine Yohanan's reports using the distinction between rested and newly produced flame, without deciding the sequencing over a cup. -/

def both (p : Person) (rested : Prop) (blessing : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (rested → blessing)

def generated (sabbath : Prop) (rested : Prop) (blessing : Prop) := ¬rested → (blessing ↔ sabbath)

theorem uniqueRefusal (sabbath : Prop) (rested : Prop) (blessing : Prop) : both «rabbi-yochanan-b-napacha» rested blessing → generated sabbath rested blessing → (¬blessing ↔ ¬sabbath ∧ ¬rested) := by
  unfold both generated at *
  grind

theorem whenTheEndingCanBeIdentified (rested : Prop) (blessing : Prop) : both «rabbi-yochanan-b-napacha» rested blessing → blessing → (generated True rested blessing ∧ generated False rested blessing ↔ rested) := by
  unfold both generated at *
  grind

end Talmud.RestedFlame
