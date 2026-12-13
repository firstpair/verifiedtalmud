import VerifiedTalmud.Catalog

namespace Talmud.TownDuties
open Catalog
set_option autoImplicit false

def field (p : Person) (a b : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (9≤a ∧ 9≤b)

theorem total (a b : Nat) (x : field «rabbi-yehudah-b-ilai» a b) : 18≤a+b ∧ (a+b=18 ↔ a=9 ∧ b=9) := by
  unfold field at *
  grind

theorem alternative (a b : Nat) (x : field «rabbi-yehudah-b-ilai» a b) : ¬(18≤a ∧ 18≤b) ↔ a-9<9 ∨ b-9<9 := by
  unfold field at *
  grind

end Talmud.TownDuties
