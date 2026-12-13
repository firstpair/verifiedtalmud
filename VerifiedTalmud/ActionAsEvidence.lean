import VerifiedTalmud.Catalog

namespace Talmud.ActionAsEvidence
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 1:1:3.
MODELING: Model the distinction in Rabbi Yohanan's reported answer. Conduct denotes an unambiguous action in the class being discussed. Proved means established by that action alone. -/

def rule (p : Person) (explicitThought : Prop) (conduct : Prop) (proved : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (proved ↔ conduct ∧ ¬explicitThought)

theorem whyExamplesDiverge (explicitThought : Prop) (conduct : Prop) (proved : Prop) : rule «rabbi-yochanan-b-napacha» explicitThought conduct proved → conduct → (¬proved ↔ explicitThought) := by
  unfold rule at *
  grind

theorem scopeOfSwitchingTexts (conduct : Prop) (proved : Prop) : ¬(rule «rabbi-yochanan-b-napacha» True conduct proved ↔ rule «rabbi-yochanan-b-napacha» False conduct proved) ↔ conduct := by
  unfold rule at *
  grind

end Talmud.ActionAsEvidence
