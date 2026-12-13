import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 1:1:26. Yoḥanan’s threshold is ten high and under four wide, usable from either side without exchange.
MODEL: Treat ten as a minimum height and test the cited permission only. Do not infer a general ban outside these dimensions.
-/
namespace Talmud.NarrowThresholdUse
open Catalog

def test (v : Person) (height width : Nat) (exchange : Prop) := v=«rabbi-yochanan-b-napacha» ∧ 10≤height ∧ width<4 ∧ ¬exchange

theorem criterion (h w k : Nat) (_h : test «rabbi-yochanan-b-napacha» h w False) :
    ¬test «rabbi-yochanan-b-napacha» h (w+k) False ↔ 4-w≤k := by
  simp [test] at * <;> grind

theorem boundary (h w : Nat) :
    test «rabbi-yochanan-b-napacha» h w False ∧ ¬test «rabbi-yochanan-b-napacha» h (w+1) False ∧ ¬test «rabbi-yochanan-b-napacha» h w True ↔ 10≤h ∧ w=3 := by
  simp [test] at * <;> grind

end Talmud.NarrowThresholdUse
