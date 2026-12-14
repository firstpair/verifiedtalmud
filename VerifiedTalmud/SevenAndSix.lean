import VerifiedTalmud.Catalog

namespace Talmud.SevenAndSix
open Catalog
set_option autoImplicit false

def coverage (p : Person) (k c u : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (k≤3 ∧ c≤4 ∧ k+c+u=3+4 ∧ k+c≤6)

theorem shortfall (k c u : Nat) (x : coverage «rabbi-yehoshua-b-levi» k c u) : 0<u ∧ (u=1 ↔ k+c=6) := by
  unfold coverage at *
  grind

theorem locate (k c u : Nat) (x : coverage «rabbi-yehoshua-b-levi» k c u) (h : k=3) : c≤3 ∧ c+u=4 := by
  unfold coverage at *
  grind

end Talmud.SevenAndSix
