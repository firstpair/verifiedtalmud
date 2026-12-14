import VerifiedTalmud.Catalog

namespace Talmud.SilentVoice
open Catalog

/- SOURCE: Chagigah 16b:6–7.
MODELING: Model Yehuda ben Tabbai’s prediction and the two possible explanations for silence raised against it as sufficient alternatives. Exhaustiveness is an explicit modeling assumption. -/

def reading (p : Person) (own : Prop) (appeased : Prop) (claim : Prop) (silent : Prop) := p=«yehudah-b-tabbai» ∧ (silent ↔ own ∨ appeased ∨ claim)

theorem inferenceRequiresExclusions (own : Prop) (appeased : Prop) (claim : Prop) (silent : Prop) : reading «yehudah-b-tabbai» own appeased claim silent → ¬appeased → ¬claim → (silent ↔ own) := by
  unfold reading at *
  grind

theorem counterexamples  : reading «yehudah-b-tabbai» False True False True ∧ reading «yehudah-b-tabbai» False False True True ∧ reading «yehudah-b-tabbai» True False False True := by
  unfold reading at *
  grind

end Talmud.SilentVoice
