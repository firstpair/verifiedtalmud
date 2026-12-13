import VerifiedTalmud.Catalog

namespace Talmud.GiftExposure
open Catalog
set_option autoImplicit false

def noGap (p : Person) (a c e : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (a≤c ∧ c=e)

theorem sequence (a c e : Nat) (h : noGap «rabbi-yehudah-b-ilai» a c e) (k : a<e) : a<c ∧ ¬noGap «rabbi-yehudah-b-ilai» a a e := by
  unfold noGap at *
  grind

theorem unique (a c e k : Nat) (h : noGap «rabbi-yehudah-b-ilai» a c e) (x : a≤k) (y : k≤e) : (noGap «rabbi-yehudah-b-ilai» a k e ↔ c=k) ∧ (¬noGap «rabbi-yehudah-b-ilai» a k e ↔ 0<c-k) := by
  unfold noGap at *
  grind

end Talmud.GiftExposure
