import VerifiedTalmud.Catalog

namespace Talmud.SpendingOrder
open Catalog
set_option autoImplicit false

def order (p : Person) (f c m b : Nat) := p=«rav-avira» ∧ (f<m ∧ c=m ∧ m<b)

theorem gap (f c m b : Nat) (x : order «rav-avira» f c m b) : f+2≤b ∧ f<c ∧ c<b := by
  unfold order at *
  grind

theorem minimum (f c m b : Nat) (x : order «rav-avira» f c m b) (h : b=f+2) : c=f+1 ∧ b=c+1 ∧ f+b=2*m := by
  unfold order at *
  grind

end Talmud.SpendingOrder
