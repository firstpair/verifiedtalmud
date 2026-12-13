import VerifiedTalmud.Catalog

namespace Talmud.CombinedBarrier
open Catalog
set_option autoImplicit false

def independent (p : Person) (bank wall : Nat) :=
  p = «rav-chisda» ∧ (10 ≤ bank ∨ 10 ≤ wall)

theorem difference (b w : Nat) :
    (10 ≤ b+w ∧ ¬independent «rav-chisda» b w) ↔ b<10 ∧ w<10 ∧ 10-b ≤ w := by
  unfold independent at *
  grind

theorem equalParts (n : Nat) :
    (10 ≤ n+n ∧ ¬independent «rav-chisda» n n) ↔ 5 ≤ n ∧ n<10 := by
  unfold independent at *
  grind

end Talmud.CombinedBarrier
