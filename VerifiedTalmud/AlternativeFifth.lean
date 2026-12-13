import VerifiedTalmud.Catalog

namespace Talmud.AlternativeFifth
open Catalog
set_option autoImplicit false

def five (p : Person) (r c : Nat) := p=«abaye» ∧ 3+r+c=5 ∧ r=1 ∧ c≤1

theorem need (r c : Nat) (h : five «abaye» r c) : c=1 ∧ ¬five «abaye» r 0 := by
  unfold five at *
  grind

theorem replace (r : Nat) : five «abaye» r 1 ↔ 3+r=4 := by
  unfold five at *
  grind

end Talmud.AlternativeFifth
