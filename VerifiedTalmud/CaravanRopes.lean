import VerifiedTalmud.Catalog

namespace Talmud.CaravanRopes
open Catalog
set_option autoImplicit false

def area (p : Person) (n a : Nat) := p=«rabbi-yose-b-yehudah» ∧ (1≤n ∧ n≤3 ∧ (a≤2 ∨ n=3 ∧ a≤6))

theorem third (a : Nat) : (area «rabbi-yose-b-yehudah» 3 a ∧ ¬area «rabbi-yose-b-yehudah» 2 a) ↔ 2<a ∧ a≤6 := by
  unfold area at *
  grind

theorem two (a : Nat) : (area «rabbi-yose-b-yehudah» 1 a ↔ area «rabbi-yose-b-yehudah» 2 a) ∧ (area «rabbi-yose-b-yehudah» 2 a → area «rabbi-yose-b-yehudah» 3 a) := by
  unfold area at *
  grind

end Talmud.CaravanRopes
