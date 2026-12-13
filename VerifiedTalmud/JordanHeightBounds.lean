import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 34a:1-3. Rabbi Yehuda’s twelve-mil height is challenged by Rabbi Elazar son of Rabbi Shimon, who describes more than three hundred mil.
MODEL: Compare heights in whole mil as reported, without deriving a water flow model. The second description gives a strict lower bound.
-/
namespace Talmud.JordanHeightBounds
open Catalog

def test (v : Person) (h : Nat) := v=«rabbi-yehudah-b-ilai» ∧ h=12 ∨ v=«rabbi-elazar-b-shimon» ∧ 300<h

theorem criterion (x y : Nat) (p : test «rabbi-yehudah-b-ilai» x) (q : test «rabbi-elazar-b-shimon» y) :
    25*x<y ∧ 289≤y-x := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-elazar-b-shimon»] at * <;> omega

theorem boundary (x y : Nat) (p : test «rabbi-yehudah-b-ilai» x) (q : test «rabbi-elazar-b-shimon» y) (r : ¬test «rabbi-elazar-b-shimon» (y-1)) :
    y=25*x+1 := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-elazar-b-shimon»] at * <;> omega

end Talmud.JordanHeightBounds
