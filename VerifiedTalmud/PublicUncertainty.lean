import VerifiedTalmud.Catalog

namespace Talmud.PublicUncertainty
open Catalog
set_option autoImplicit false

def policy (p : Person) (l b v : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (l ∧ ¬b ∧ v)

theorem distinction (l b v : Prop) (x : policy «rabbi-yochanan-b-napacha» l b v) : ¬(l → b) ∧ ¬(v → ¬l) := by
  unfold policy at *
  grind

theorem change (l b v : Prop) (x : policy «rabbi-yochanan-b-napacha» l b v) : ¬((l ↔ b) ∧ (l ↔ v)) ∧ ((l ↔ v) ∧ ¬(l ↔ b)) := by
  unfold policy at *
  grind

end Talmud.PublicUncertainty
