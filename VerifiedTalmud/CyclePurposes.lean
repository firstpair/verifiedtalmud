import VerifiedTalmud.Catalog

namespace Talmud.CyclePurposes
open Catalog
set_option autoImplicit false

def reset (p : Person) (b c : Nat) := p=«rabbah-b-nachmani» ∧ ((b=12 ∧ c=8) ∨ (b=13 ∧ c=7))

theorem total (b c : Nat) (x : reset «rabbah-b-nachmani» b c) : b+c=20 ∧ 7≤c ∧ c≤17 := by
  unfold reset at *
  grind

theorem purposes (b c : Nat) (x : reset «rabbah-b-nachmani» b c) : (7<c ↔ b=12) ∧ c-7≤1 := by
  unfold reset at *
  grind

end Talmud.CyclePurposes
