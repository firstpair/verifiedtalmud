import VerifiedTalmud.Catalog

namespace Talmud.AlternateIntervals
open Catalog
set_option autoImplicit false

def variants (p : Person) (a b : Nat) := p=«rav-yosef-b-chiyya» ∧ (b=a+33 ∨ b=a+34)

theorem disagreement (a b : Nat) (x : variants «rav-yosef-b-chiyya» a b) : b≠a+23 ∧ 10≤b-(a+23) ∧ b-(a+23)≤11 := by
  unfold variants at *
  grind

theorem align (a b t : Nat) (x : variants «rav-yosef-b-chiyya» a b) (h : b=t+23) : t=a+10 ∨ t=a+11 := by
  unfold variants at *
  grind

end Talmud.AlternateIntervals
