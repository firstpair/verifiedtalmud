import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 3:12:5. The account qualifies the thirty-day claim reported by Rav Huna in Rav’s name by restricting it to an undisclosed status.
MODEL: A compatibility check on the narrative’s upper bound only. Publicity p removes that bound without guaranteeing any lifespan. This makes no empirical claim.
-/
namespace Talmud.PublicStatusUpperBound
open Catalog

def test (v w : Person) (p : Prop) (d : Nat) := v=«rav-huna» ∧ w=«rav» ∧ ((¬p → d≤30))

theorem criterion (d : Nat) :
    test «rav-huna» «rav» True d ∧ ¬test «rav-huna» «rav» False d ↔ 30<d := by
  simp [test,«rav-huna»,«rav»] at * <;> grind

theorem boundary (x y : Nat) (q : test «rav-huna» «rav» False x) :
    ¬test «rav-huna» «rav» False (x+y) ↔ 30-x<y := by
  simp [test,«rav-huna»,«rav»] at * <;> grind

end Talmud.PublicStatusUpperBound
