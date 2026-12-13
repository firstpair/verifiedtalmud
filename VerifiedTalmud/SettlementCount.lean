import VerifiedTalmud.Catalog

namespace Talmud.SettlementCount
open Catalog
set_option autoImplicit false

def crosses (p : Person) (direct : Nat) := p = «rav-yosef-b-chiyya» ∧ 3 ≤ direct

theorem inference (a b : Nat) :
    (crosses «rav-yosef-b-chiyya» (a+b) ∧ ¬crosses «rav-yosef-b-chiyya» a) ↔ a<3 ∧ 3-a ≤ b := by
  unfold crosses at *
  grind

theorem minimum (x y : Nat) (h : 0 < x) (k : x < 3)
    (m : crosses «rav-yosef-b-chiyya» (x+y)) (small : ¬crosses «rav-yosef-b-chiyya» (x+y-1)) :
    (x=1 ∧ y=2) ∨ (x=2 ∧ y=1) := by
  unfold crosses at *
  grind

end Talmud.SettlementCount
