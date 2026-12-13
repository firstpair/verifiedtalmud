import VerifiedTalmud.Catalog

namespace Talmud.FlightComparison
open Catalog
set_option autoImplicit false

def flights (p : Person) (s g m : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (s=1 ∧ g=2 ∧ m=s)

theorem comparison (s g m : Nat) (x : flights «rabbi-yochanan-b-napacha» s g m) : m<g ∧ g-m=1 ∧ s+g=3 := by
  unfold flights at *
  grind

theorem combined (s g m n : Nat) (x : flights «rabbi-yochanan-b-napacha» s g m) : n*g=n*m+n ∧ (n*g=n*m ↔ n=0) := by
  unfold flights at *
  grind

end Talmud.FlightComparison
