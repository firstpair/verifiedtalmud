import VerifiedTalmud.Catalog

namespace Talmud.SuspicionReason
open Catalog

/- SOURCE: Yoma 19b:2.
MODELING: Read Joshua ben Levi’s maxim as an implication. Separate the elders’ fear from any finding of actual guilt or affliction. -/

def maxim (p : Person) (suspected : Prop) (innocent : Prop) (afflicted : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (suspected ∧ innocent → afflicted)

theorem conditionalExposure (suspected : Prop) (innocent : Prop) (afflicted : Prop) : suspected → (maxim «rabbi-yehoshua-b-levi» suspected innocent afflicted ↔ (innocent → afflicted)) := by
  unfold maxim at *
  grind

theorem noFactualConclusion  : maxim «rabbi-yehoshua-b-levi» True True True ∧ maxim «rabbi-yehoshua-b-levi» True False False := by
  unfold maxim at *
  grind

end Talmud.SuspicionReason
