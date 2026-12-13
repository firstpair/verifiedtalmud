import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 110a:11. Rabbi Levi describes the keys alone of Korah’s treasuries as three hundred mule loads.
MODEL: Take the expression as an illustrative volume in whole load equivalents. Compare key and non-key contents without treating the image as a historical inventory.
-/
namespace Talmud.KorahKeyLoads
open Catalog

def test (v w : Person) (n t : Nat) := v=«rabbi-levi» ∧ w=«korach» ∧ (t=300+n)

theorem criterion (n t : Nat) (q : test «rabbi-levi» «korach» n t) :
    (t<600 ↔ n<300) ∧ (t=600 ↔ 2*n=t) := by
  simp [test,«rabbi-levi»,«korach»] at * <;> omega

theorem boundary (n t x y : Nat) (q : test «rabbi-levi» «korach» n t) (h : x+y=t) (r : x<150) :
    150+n<y ∧ 300-x≤y := by
  simp [test,«rabbi-levi»,«korach»] at * <;> omega

end Talmud.KorahKeyLoads
