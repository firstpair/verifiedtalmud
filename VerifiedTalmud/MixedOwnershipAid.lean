import VerifiedTalmud.Catalog

namespace Talmud.MixedOwnershipAid
open Catalog
set_option autoImplicit false

def duty (p : Person) (d u l : Prop) := p=«shimon-bar-yochai» ∧ (u ∧ (l ↔ d))

theorem disagreement (d u l : Prop) (x : duty «shimon-bar-yochai» d u l) : (¬((u ↔ d) ∧ (l ↔ d)) ↔ ¬d) ∧ (l → u) := by
  unfold duty at *
  grind

theorem reverse (d u l a b : Prop) (x : duty «shimon-bar-yochai» d u l) (y : duty «shimon-bar-yochai» (¬d) a b) : (u ↔ a) ∧ (l ↔ ¬b) ∧ (l ∨ b) := by
  unfold duty at *
  grind

end Talmud.MixedOwnershipAid
