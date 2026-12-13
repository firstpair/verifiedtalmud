import VerifiedTalmud.Catalog

namespace Talmud.AdditionalInclusion
open Catalog
set_option autoImplicit false

def reading (p : Person) (b i : Prop) := p=«shimon-bar-yochai» ∧ ((b ∨ i) ∧ (b → ¬i))

theorem necessity (b i : Prop) (x : reading «shimon-bar-yochai» b i) : (¬b ↔ i) ∧ ¬(b ∧ i) := by
  unfold reading at *
  grind

theorem contrast (b : Prop) : ¬(reading «shimon-bar-yochai» b True ∧ reading «shimon-bar-yochai» b False) ∧ (reading «shimon-bar-yochai» b False ↔ b) := by
  unfold reading at *
  grind

end Talmud.AdditionalInclusion
