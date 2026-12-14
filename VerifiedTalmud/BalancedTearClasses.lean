import VerifiedTalmud.Catalog

namespace Talmud.BalancedTearClasses
open Catalog
set_option autoImplicit false

def selection (p : Person) (g b : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (g≤3 ∧ b≤3)

theorem forced (g b : Nat) (x : selection «rabbi-yochanan-b-napacha» g b) (k : 4≤g+b) : 0<g ∧ 0<b := by
  unfold selection at *
  grind

theorem balanced (g b : Nat) (x : selection «rabbi-yochanan-b-napacha» g b) (k : g+b=5) : (g=3 ∧ b=2) ∨ (g=2 ∧ b=3) := by
  unfold selection at *
  grind

end Talmud.BalancedTearClasses
