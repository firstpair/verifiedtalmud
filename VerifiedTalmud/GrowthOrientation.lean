import VerifiedTalmud.Catalog

namespace Talmud.GrowthOrientation
open Catalog

/- SOURCE: Sukkah 45b:2–3.
MODELING: For a vertically held plant that grows upward, model Shimon bar Yohai's required orientation by a tip strictly above its base. Vertical translation preserves the order. Consider inversion separately. The other readings of standing are not treated as additional physical requirements. -/

def direction (p : Person) (baseHeight : Nat) (tipHeight : Nat) (fulfilled : Prop) := p=«shimon-bar-yochai» ∧ (fulfilled → baseHeight<tipHeight)

theorem raisingDoesNotRepairInversion (baseHeight : Nat) (tipHeight : Nat) (shift : Nat) (fulfilled : Prop) : direction «shimon-bar-yochai» (baseHeight+shift) (tipHeight+shift) fulfilled ↔ direction «shimon-bar-yochai» baseHeight tipHeight fulfilled := by
  unfold direction at *
  grind

theorem mutuallyExclusiveClaims (baseHeight : Nat) (tipHeight : Nat) (shift : Nat) (fulfilled : Prop) : direction «shimon-bar-yochai» baseHeight tipHeight fulfilled → direction «shimon-bar-yochai» (tipHeight+shift) (baseHeight+shift) fulfilled → ¬fulfilled := by
  unfold direction at *
  grind

end Talmud.GrowthOrientation
