import VerifiedTalmud.Catalog

namespace Talmud.RoofDoorway
open Catalog
set_option autoImplicit false

def outside (p : Person) (height : Nat) (door : Prop) :=
  10 ≤ height ∨ (p = «rabbi-yehudah-b-ilai» ∧ door)

theorem extra (h : Nat) (d : Prop) : (outside «rabbi-yehudah-b-ilai» h d ∧ h < 10) ↔ d ∧ h < 10 := by
  unfold outside at *
  grind

theorem raise (h n : Nat) (d : Prop) :
    (¬outside «rabbi-yehudah-b-ilai» h d ∧ outside «rabbi-yehudah-b-ilai» (h+n) d) ↔ ¬d ∧ h < 10 ∧ 10-h ≤ n := by
  unfold outside at *
  grind

end Talmud.RoofDoorway
