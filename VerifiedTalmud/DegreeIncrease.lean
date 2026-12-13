import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 1:6:2. Yohanan treats both sources as biblical. The passage contrasts second and third degrees in contact with first degree.
MODEL: Smaller positive indices are stronger. Retain the stronger of the original degree and the newly induced second degree.
-/
namespace Talmud.DegreeIncrease
open Catalog

def contact (v : Person) (n : Nat) := if v=«rabbi-yochanan-b-napacha» then min n 2 else n

theorem increase (n : Nat) (lo : 2≤n) (hi : n≤3) :
    contact «rabbi-yochanan-b-napacha» n < n ↔ n=3 := by
  simp [contact] <;> omega

theorem repeats (n : Nat) :
    contact «rabbi-yochanan-b-napacha» (contact «rabbi-yochanan-b-napacha» n) =
    contact «rabbi-yochanan-b-napacha» n := by
  simp [contact] <;> omega

end Talmud.DegreeIncrease
