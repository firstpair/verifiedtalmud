import VerifiedTalmud.Catalog

namespace Talmud.DoorMeasure
open Catalog
set_option autoImplicit false

def partition (p : Person) (a b u v : Nat) := p=«rav-chisda» ∧ (a+b>0 ∧ a+b=u+v ∧ a=u)

theorem difference (a b u v : Nat) (h : partition «rav-chisda» a b u v) : b=v ∧ (a>b ↔ u>v) := by
  unfold partition at *
  grind

theorem transfer (a b u v : Nat) (h : partition «rav-chisda» a b u v) (k : 0<b) : partition «rav-chisda» (a+1) (b-1) (u+1) (v-1) ∧ ¬partition «rav-chisda» (a+1) (b-1) u v := by
  unfold partition at *
  grind

end Talmud.DoorMeasure
