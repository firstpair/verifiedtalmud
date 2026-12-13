import VerifiedTalmud.Catalog

namespace Talmud.PalaceReaders
open Catalog
set_option autoImplicit false

def reading (p : Person) (n : Nat) := p=«rav-yosef-b-chiyya» ∧ (n=3 ∨ n=5 ∨ n=7)

theorem middle (a b c : Nat) (x : reading «rav-yosef-b-chiyya» a) (y : reading «rav-yosef-b-chiyya» b) (z : reading «rav-yosef-b-chiyya» c) (h : a<b) (k : b<c) : a+c=2*b ∧ a+b+c=15 := by
  unfold reading at *
  grind

theorem replacement (a b : Nat) (x : reading «rav-yosef-b-chiyya» a) (y : reading «rav-yosef-b-chiyya» b) (h : a<b) : (b=a+2 ∨ b=a+4) ∧ (b=a+4 → ¬reading «rav-yosef-b-chiyya» (a+1) ∧ reading «rav-yosef-b-chiyya» (a+2)) := by
  unfold reading at *
  grind

end Talmud.PalaceReaders
