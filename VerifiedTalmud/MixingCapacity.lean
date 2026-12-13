import VerifiedTalmud.Catalog

namespace Talmud.MixingCapacity
open Catalog
set_option autoImplicit false

def mixable (p : Person) (n : Nat) := p=«rav-zera» ∧ (0<n ∧ n≤60)

theorem combine (n m : Nat) (h : mixable «rav-zera» n) (x : mixable «rav-zera» m) : (¬mixable «rav-zera» (n+m) ↔ 60-n<m) ∧ n+m≤120 := by
  unfold mixable at *
  grind

theorem split (n : Nat) (a : 60<n) : (mixable «rav-zera» 60 ∧ mixable «rav-zera» (n-60) ↔ n≤120) := by
  unfold mixable at *
  grind

end Talmud.MixingCapacity
