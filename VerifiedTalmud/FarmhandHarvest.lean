import VerifiedTalmud.Catalog

namespace Talmud.FarmhandHarvest
open Catalog
set_option autoImplicit false

def reading (p : Person) (o h a b : Prop) := p=«shimon-bar-yochai» ∧ (a ∧ (b ↔ o ∨ h))

theorem identify (o h a b : Prop) (x : reading «shimon-bar-yochai» o h a b) : (a ∧ ¬b ↔ ¬o ∧ ¬h) := by
  unfold reading at *
  grind

theorem switching (o a b : Prop) (x : reading «shimon-bar-yochai» o False a b) (c : Prop) (y : reading «shimon-bar-yochai» o True a c) : ((b ↔ c) ↔ o) ∧ (b → c) := by
  unfold reading at *
  grind

end Talmud.FarmhandHarvest
