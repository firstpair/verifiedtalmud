import VerifiedTalmud.Catalog

namespace Talmud.ReadingBlessingPositions
open Catalog
set_option autoImplicit false

def paired (p : Person) (a r b : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (a<r ∧ r<b)

theorem distinct (a r b : Nat) (h : paired «rabbi-yochanan-b-napacha» a r b) : a+2≤b ∧ ¬ paired «rabbi-yochanan-b-napacha» a r a := by
  unfold paired at *
  grind

theorem span (a r b s : Nat) (x : paired «rabbi-yochanan-b-napacha» a r b) (y : paired «rabbi-yochanan-b-napacha» a s b) (k : b=a+2) : r=s ∧ s=a+1 := by
  unfold paired at *
  grind

end Talmud.ReadingBlessingPositions
