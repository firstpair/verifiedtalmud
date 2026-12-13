import VerifiedTalmud.Catalog

namespace Talmud.WitnessRecantation
open Catalog
set_option autoImplicit false

def order (p : Person) (a b c : Nat) := p=«shimon-b-shetach» ∧ (a<b ∧ b<c)

theorem late (a b c : Nat) (h : order «shimon-b-shetach» a b c) : a+2≤c ∧ ¬order «shimon-b-shetach» a c b := by
  unfold order at *
  grind

theorem review (a b c d : Nat) (x : order «shimon-b-shetach» a b c) (k : c≤d) : order «shimon-b-shetach» a b d ∧ d-a≥2 := by
  unfold order at *
  grind

end Talmud.WitnessRecantation
