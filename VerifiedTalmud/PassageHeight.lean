import VerifiedTalmud.Catalog

namespace Talmud.PassageHeight
open Catalog
set_option autoImplicit false

def changeNeeded (p : Person) (h w : Nat) (frame : Prop) :=
  (p ≠ «rabbi-yehudah-b-ilai» ∧ 20 < h) ∨ (10 < w ∧ ¬frame)

theorem gap (h w : Nat) (f : Prop) (q : Person) (first : q ≠ «rabbi-yehudah-b-ilai») :
    changeNeeded q h w f ∧ ¬changeNeeded «rabbi-yehudah-b-ilai» h w f ↔
    20 < h ∧ (w ≤ 10 ∨ f) := by
  unfold changeNeeded at *
  grind

theorem frameOnly (h w : Nat) (q : Person) (first : q ≠ «rabbi-yehudah-b-ilai») :
    (changeNeeded q h w False ∧ ¬changeNeeded q h w True) ↔ h ≤ 20 ∧ 10 < w := by
  unfold changeNeeded at *
  grind

end Talmud.PassageHeight
