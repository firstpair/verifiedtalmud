import VerifiedTalmud.Catalog

namespace Talmud.InheritedSales
open Catalog
set_option autoImplicit false

def sale (p : Person) (n : Nat) (v : Prop) := p=«rava» ∧ (v ↔ 18≤n) ∨ p=«rav-huna-b-chinana» ∧ (v ↔ 20≤n)

theorem divergence (n : Nat) : (sale «rava» n True ∧ sale «rav-huna-b-chinana» n False) ↔ n=18 ∨ n=19 := by
  have distinct : «rava» ≠ «rav-huna-b-chinana» := by decide
  unfold sale at *
  grind

theorem wait (n k : Nat) (x : sale «rava» n True) (y : sale «rav-huna-b-chinana» n False) : (sale «rav-huna-b-chinana» (n+k) True ↔ 20-n≤k) ∧ 20-n≤2 := by
  have distinct : «rava» ≠ «rav-huna-b-chinana» := by decide
  unfold sale at *
  grind

end Talmud.InheritedSales
