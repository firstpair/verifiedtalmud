import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 8:1:15. Rabbi Abba reports Rav Hisda’s restriction of the common quarter measure for remaining liquids and waste water.
MODEL: Consider a move between houses. Use integral subunits of a fixed positive quartarius q and compare separate quantities. Do not assume a legal rule of aggregation.
-/
namespace Talmud.MovingLiquidMeasure
open Catalog

def test (v w : Person) (q a b : Nat) := v=«rabbi-abba» ∧ w=«rav-chisda» ∧ (0<q ∧ q≤a ∧ q≤b)

theorem criterion (q a b : Nat) (h : test «rabbi-abba» «rav-chisda» q a b) :
    2*q≤a+b ∧ (a+b=2*q ↔ a=q ∧ b=q) := by
  simp [test,«rabbi-abba»,«rav-chisda»] at * <;> grind

theorem boundary (q a b k : Nat) (h : test «rabbi-abba» «rav-chisda» q a b) :
    test «rabbi-abba» «rav-chisda» q (a+k) (b-k) ↔ k≤b-q := by
  simp [test,«rabbi-abba»,«rav-chisda»] at * <;> grind

end Talmud.MovingLiquidMeasure
