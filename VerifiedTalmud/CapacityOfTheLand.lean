import VerifiedTalmud.Catalog

namespace Talmud.CapacityOfTheLand
open Catalog
set_option autoImplicit false

def reports (p : Person) (c o : Nat) := p=«ulla» ∧ (c<600000 ∧ 600000≤o)

theorem gap (c o : Nat) (h : reports «ulla» c o) : c<o ∧ 600000-c≤o-c := by
  unfold reports at *
  grind

theorem constant (c : Nat) : ¬reports «ulla» c c ∧ ¬reports «ulla» (c+1) c := by
  unfold reports at *
  grind

end Talmud.CapacityOfTheLand
