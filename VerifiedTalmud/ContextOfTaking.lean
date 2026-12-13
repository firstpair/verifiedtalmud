import VerifiedTalmud.Catalog

namespace Talmud.ContextOfTaking
open Catalog

/- SOURCE: Yevamot 97a:13–14.
MODELING: Model Abaye's context-sensitive interpretation of unspecified taking as formal acquisition where possible and physical union otherwise. Compare the uniform formal reading raised by Rav Pappa's question. -/

def adapted (p : Person) (eligible : Prop) (union : Prop) (formal : Prop) := p=abaye ∧ ((eligible ∧ formal) ∨ (¬eligible ∧ union))

def uniform (formal : Prop) := formal

theorem exactDisagreement (eligible : Prop) (union : Prop) (formal : Prop) : ¬(adapted abaye eligible union formal ↔ uniform formal) ↔ ¬eligible ∧ ¬(union ↔ formal) := by
  unfold adapted uniform at *
  grind

theorem consistentFacts (eligible : Prop) (union : Prop) (formal : Prop) : (formal → eligible) → (uniform formal → adapted abaye eligible union formal) ∧ (adapted abaye eligible union formal ∧ ¬uniform formal ↔ ¬eligible ∧ union) := by
  unfold adapted uniform at *
  grind

end Talmud.ContextOfTaking
