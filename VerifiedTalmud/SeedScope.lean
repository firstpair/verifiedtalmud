import VerifiedTalmud.Catalog

namespace Talmud.SeedScope
open Catalog
set_option autoImplicit false

def weakens (p : Person) (s o g : Prop) := p=«rava» ∧ (s ∨ o ∧ g)

theorem contrast (s g : Prop) : ¬(weakens «rava» s True g ↔ weakens «rava» s False g) ↔ ¬s ∧ g := by
  unfold weakens at *
  grind

theorem cluster (s g : Prop) (a : s) : weakens «rava» s False g ∧ weakens «rava» s True g := by
  unfold weakens at *
  grind

end Talmud.SeedScope
