import VerifiedTalmud.Catalog

namespace Talmud.GuardingStartDebate
open Catalog
set_option autoImplicit false

def comparison (p : Person) (s k g : Nat) := p=«rava» ∧ (g≤k ∧ ¬(g≤s))

theorem point (s k g : Nat) (x : comparison «rava» s k g) : (0<g-s ∧ g-s≤k-s) ∧ (k-g)+(g-s)=k-s := by
  unfold comparison at *
  grind

theorem test (s k b : Nat) (a : s<k) (c : k<b) : comparison «rava» s k k ∧ ¬(comparison «rava» s k b) ∧ ¬(comparison «rava» s k s) := by
  unfold comparison at *
  grind

end Talmud.GuardingStartDebate
