import VerifiedTalmud.Catalog

namespace Talmud.ChariotTime
open Catalog
set_option autoImplicit false

def timing (p : Person) (o d m : Nat) := p=«rabbi-elazar-b-pedat» ∧ (o<m ∧ d≤m)

theorem missed (o d m : Nat) (h : timing «rabbi-elazar-b-pedat» o d m) : ¬∃ t : Nat, m≤t ∧ t<d := by
  unfold timing at *
  grind

theorem later (o d m u : Nat) (h : timing «rabbi-elazar-b-pedat» o d m) (a : m≤u) : o<u ∧ d≤u ∧ ¬u<d := by
  unfold timing at *
  grind

end Talmud.ChariotTime
