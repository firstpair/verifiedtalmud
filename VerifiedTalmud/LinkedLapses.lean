import VerifiedTalmud.Catalog

namespace Talmud.LinkedLapses
open Catalog
set_option autoImplicit false

def reach (p : Person) (i j : Nat) := 1≤i ∧ i≤3 ∧ 1≤j ∧ j≤3 ∧ (p=«rava» ∧ i≤j+1 ∧ j≤i+1 ∨ p=«abaye»)

theorem middle (i : Nat) : (reach «rava» i 1 ∧ reach «rava» i 3) ↔ i=2 := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold reach at *
  grind

theorem remote (i j : Nat) : (reach «abaye» i j ∧ ¬ reach «rava» i j) ↔ (i=1 ∧ j=3 ∨ i=3 ∧ j=1) := by
  have distinct : «rava» ≠ «abaye» := by decide
  unfold reach at *
  grind

end Talmud.LinkedLapses
