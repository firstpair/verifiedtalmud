import VerifiedTalmud.Catalog

namespace Talmud.DippingMeasure
open Catalog
set_option autoImplicit false

def dip (p : Person) (i c m : Nat) := p=«rava» ∧ m≤i ∧ m≤c

theorem bound (i c m : Nat) : dip «rava» i c m ↔ m≤min i c := by
  unfold dip at *
  grind

theorem addition (i c m k : Nat) (x : i<m) : ¬dip «rava» i (c+k) m ∧ (dip «rava» (i+k) c m ↔ m≤c ∧ m-i≤k) := by
  unfold dip at *
  grind

end Talmud.DippingMeasure
