import VerifiedTalmud.Catalog

namespace Talmud.CentralMeals
open Catalog
set_option autoImplicit false

def edge (p : Person) (a b : Nat) := p=«shimon-bar-yochai» ∧ (a≤2 ∧ b≤2 ∧ ((a=1 ∧ b≠1) ∨ (b=1 ∧ a≠1)))

theorem returnTrip (a b : Nat) (h : edge «shimon-bar-yochai» a b) : edge «shimon-bar-yochai» b a ∧ a≠b := by
  unfold edge at *
  grind

theorem limit (a : Nat) (h : edge «shimon-bar-yochai» 0 a) (_k : edge «shimon-bar-yochai» a 2) : a=1 ∧ ¬edge «shimon-bar-yochai» 0 2 := by
  unfold edge at *
  grind

end Talmud.CentralMeals
