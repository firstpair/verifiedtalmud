import VerifiedTalmud.Catalog

namespace Talmud.RedemptionValue
open Catalog
set_option autoImplicit false

def floorFits (p : Person) (m : Nat) := p=«rav-yosef-b-chiyya» ∧ m≤1

theorem bound (m : Nat) (h : floorFits «rav-yosef-b-chiyya» m) (x : 0<m) : m=1 ∧ ¬floorFits «rav-yosef-b-chiyya» (m+1) := by
  unfold floorFits at *
  grind

theorem underdetermined (m : Nat) : (floorFits «rav-yosef-b-chiyya» m ∧ floorFits «rav-yosef-b-chiyya» (m+1)) ↔ m=0 := by
  unfold floorFits at *
  grind

end Talmud.RedemptionValue
