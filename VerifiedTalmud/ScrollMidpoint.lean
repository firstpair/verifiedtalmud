import VerifiedTalmud.Catalog

namespace Talmud.ScrollMidpoint
open Catalog
set_option autoImplicit false

def half (p : Person) (a b : Nat) := p=«rav-yosef-b-chiyya» ∧ (a<b)

theorem sensitivity (a b : Nat) (h : half «rav-yosef-b-chiyya» a b) : (¬half «rav-yosef-b-chiyya» (a+1) b ↔ b=a+1) ∧ half «rav-yosef-b-chiyya» a (b+1) := by
  unfold half at *
  grind

theorem robust (a b k : Nat) (h : half «rav-yosef-b-chiyya» a b) : (half «rav-yosef-b-chiyya» (a+k) b ↔ k<b-a) ∧ (b≤a+k ↔ b-a≤k) := by
  unfold half at *
  grind

end Talmud.ScrollMidpoint
