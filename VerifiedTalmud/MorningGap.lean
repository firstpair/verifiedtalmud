import VerifiedTalmud.Catalog

namespace Talmud.MorningGap
open Catalog
set_option autoImplicit false

def morning (p : Person) (h : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (h≤4)

theorem difference (h : Nat) : (h≤6 ∧ ¬morning «rabbi-yehudah-b-ilai» h) ↔ h=5 ∨ h=6 := by
  unfold morning at *
  grind

theorem opposite (h k : Nat) (x : morning «rabbi-yehudah-b-ilai» h) (y : ¬morning «rabbi-yehudah-b-ilai» k) : h<k ∧ ¬morning «rabbi-yehudah-b-ilai» (h+k) := by
  unfold morning at *
  grind

end Talmud.MorningGap
