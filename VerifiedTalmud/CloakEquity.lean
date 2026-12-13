import VerifiedTalmud.Catalog

namespace Talmud.CloakEquity
open Catalog
set_option autoImplicit false

def withheld (p : Person) (d r : Nat) := (p=«rabbi-akiva» ∨ p=«rabbi-yishmael-b-elisha») ∧ d+r≤10000

theorem maximum (r : Nat) : withheld «rabbi-akiva» 1000 r ↔ r≤9000 := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» := by decide
  unfold withheld at *
  grind

theorem trade (d r n : Nat) (x : n≤r) : withheld «rabbi-akiva» d r ↔ withheld «rabbi-yishmael-b-elisha» (d+n) (r-n) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» := by decide
  unfold withheld at *
  grind

end Talmud.CloakEquity
