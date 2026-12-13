import VerifiedTalmud.Catalog
/-! 79a:7. BOUNDARY With the prescribed plank, compare single horizontal or vertical offsets in integral handbreadths. -/
namespace Talmud.BalconyOffset
open Catalog

def joined (p : Person) (a b : Nat) := p = «rava» ∧ a < b+3 ∧ b < a+3

theorem symmetric (a b : Nat) : joined «rava» a b ↔ joined «rava» b a := by simp [joined,and_comm]

theorem threshold (a gap : Nat) :
    (joined «rava» a (a+gap) ∧ ¬joined «rava» a (a+gap+1)) ↔ gap = 2 := by
  simp [joined]; omega

end Talmud.BalconyOffset
