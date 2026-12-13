import VerifiedTalmud.Catalog

namespace Talmud.CornerSteps
open Catalog
set_option autoImplicit false

def omissions (p : Person) (n o : Nat) := p=«rava» ∧ (n+o=4 ∧ o≤3)

theorem minimum (n o : Nat) (x : omissions «rava» n o) : 1≤n ∧ (n=1 ↔ o=3) := by
  unfold omissions at *
  grind

theorem exhaust (n o : Nat) (x : omissions «rava» n o) : ¬omissions «rava» 0 (o+n) ∧ o+n=4 := by
  unfold omissions at *
  grind

end Talmud.CornerSteps
