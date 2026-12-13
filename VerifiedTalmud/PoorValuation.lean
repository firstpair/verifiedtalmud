import VerifiedTalmud.Catalog

namespace Talmud.PoorValuation
open Catalog
set_option autoImplicit false

def valuation (p : Person) (a b c : Nat) := p=«rabbi-yishmael-b-elisha» ∧ (a≤b ∧ c=b)

theorem excess (a b c : Nat) (h : valuation «rabbi-yishmael-b-elisha» a b c) : c-a=b-a ∧ (a<c ↔ a≠b) := by
  unfold valuation at *
  grind

theorem bound (a b c t : Nat) (h : valuation «rabbi-yishmael-b-elisha» a b c) (k : a≤t) (l : t≤b) : t≤c ∧ c-t≤b-a ∧ (c-t=b-a ↔ t=a) := by
  unfold valuation at *
  grind

end Talmud.PoorValuation
