import VerifiedTalmud.Catalog

namespace Talmud.MustardEstate
open Catalog
set_option autoImplicit false

def yieldOf (p : Person) (a b t : Nat) := p=«rav-yosef-b-chiyya» ∧ (t=9+a+b)

theorem bound (a b t : Nat) (h : yieldOf «rav-yosef-b-chiyya» a b t) : 9≤t ∧ (t=9 ↔ a=0 ∧ b=0) := by
  unfold yieldOf at *
  grind

theorem estimate (a b t : Nat) (h : yieldOf «rav-yosef-b-chiyya» a b t) : (t=27 ↔ a+b=18) ∧ (a<9 → t=27 → 9<b) := by
  unfold yieldOf at *
  grind

end Talmud.MustardEstate
