import VerifiedTalmud.Catalog

namespace Talmud.SequentialPresentations
open Catalog
set_option autoImplicit false

def slots (p : Person) (b g : Nat) := p=«rava» ∧ b=g ∨ p=«rabbi-yirmeyah» ∧ g=b+8

theorem conflict (b g : Nat) (x : slots «rava» b g) : ¬(b+7<g) ∧ ¬slots «rabbi-yirmeyah» b g := by
  have distinct : «rava» ≠ «rabbi-yirmeyah» := by decide
  unfold slots at *
  grind

theorem minimal (b g : Nat) (x : b+7<g) : b+8≤g ∧ (slots «rabbi-yirmeyah» b g ↔ ¬(b+8<g)) := by
  have distinct : «rava» ≠ «rabbi-yirmeyah» := by decide
  unfold slots at *
  grind

end Talmud.SequentialPresentations
