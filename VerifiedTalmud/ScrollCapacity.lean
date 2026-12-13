import VerifiedTalmud.Catalog

namespace Talmud.ScrollCapacity
open Catalog
set_option autoImplicit false

def record (p : Person) (n c : Nat) := p=«hananyah-b-hizkiyah-b-garon» ∧ (n≤c)

theorem shortfall (n c : Nat) (x : ¬ record «hananyah-b-hizkiyah-b-garon» n c) : 0<n-c ∧ c+(n-c)=n := by
  unfold record at *
  grind

theorem repair (n c k : Nat) (x : ¬ record «hananyah-b-hizkiyah-b-garon» n c) : record «hananyah-b-hizkiyah-b-garon» n (c+k) ↔ n-c≤k := by
  unfold record at *
  grind

end Talmud.ScrollCapacity
