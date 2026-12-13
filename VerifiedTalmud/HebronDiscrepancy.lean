import VerifiedTalmud.Catalog

namespace Talmud.HebronDiscrepancy
open Catalog
set_option autoImplicit false

def reckon (p : Person) (t k : Nat) := p=«king-david» ∧ (t=7*12+6+33*12 ∧ t=40*12+k)

theorem uncounted (t k : Nat) (x : reckon «king-david» t k) : k=6 ∧ t % 12=6 ∧ t/12=40 := by
  unfold reckon at *
  grind

theorem wholeYears (t k y : Nat) (h : reckon «king-david» t k) : k≠12*y ∧ (t≤12*y ↔ 41≤y) := by
  unfold reckon at *
  grind

end Talmud.HebronDiscrepancy
