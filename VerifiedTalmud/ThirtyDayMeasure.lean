import VerifiedTalmud.Catalog

namespace Talmud.ThirtyDayMeasure
open Catalog
set_option autoImplicit false

def term (p : Person) (s t : Nat) := p=«rav-matenah» ∧ (t=s+30)

theorem overlap (s t a b : Nat) (x : term «rav-matenah» s t) (y : term «rav-matenah» a b) (h : s≤a) : (a<t ↔ a-s<30) ∧ b-t=a-s := by
  unfold term at *
  grind

theorem successive (s t u : Nat) (x : term «rav-matenah» s t) (y : term «rav-matenah» t u) : u=s+60 ∧ t+t=s+u := by
  unfold term at *
  grind

end Talmud.ThirtyDayMeasure
