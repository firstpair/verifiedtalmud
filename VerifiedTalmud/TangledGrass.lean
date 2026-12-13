import VerifiedTalmud.Catalog

namespace Talmud.TangledGrass
open Catalog
set_option autoImplicit false

def contrast (p : Person) (i t : Prop) := p=«shimon-bar-yochai» ∧ (¬i ∧ t)

theorem limit (i t : Prop) (h : contrast «shimon-bar-yochai» i t) : ¬(t → i) ∧ ¬contrast «shimon-bar-yochai» i (¬t) := by
  unfold contrast at *
  grind

theorem scope (i t : Prop) (h : ¬i) : (contrast «shimon-bar-yochai» i t ↔ t) ∧ (contrast «shimon-bar-yochai» i (¬t) ↔ ¬t) := by
  unfold contrast at *
  grind

end Talmud.TangledGrass
