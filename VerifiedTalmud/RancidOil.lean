import VerifiedTalmud.Catalog

namespace Talmud.RancidOil
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 2:1:12.
MODELING: Compare the two kinds of oil in the answer to Yudan's question. The name records the questioner only, not the author of the resolution. Assume no other cause of loss. Leave Mana's generation unspecified. -/

def question (p : Person) (spoiled : Prop) (sabbatical : Prop) (initialHoly : Prop) := p=«rabbi-yudan» ∧ initialHoly ∧ spoiled ∧ ¬sabbatical

def remains (spoiled : Prop) (sabbatical : Prop) (initialHoly : Prop) := initialHoly ∧ (sabbatical ∨ ¬spoiled)

theorem contrastingTheRegimes (spoiled : Prop) (sabbatical : Prop) (initialHoly : Prop) : ¬remains spoiled sabbatical initialHoly ∧ remains spoiled True initialHoly ↔ question «rabbi-yudan» spoiled sabbatical initialHoly := by
  unfold question remains at *
  grind

theorem recoveringSpoilage (spoiled : Prop) (sabbatical : Prop) (initialHoly : Prop) : initialHoly → ¬remains spoiled sabbatical initialHoly → spoiled ∧ ¬sabbatical := by
  unfold remains at *
  grind

end Talmud.RancidOil
