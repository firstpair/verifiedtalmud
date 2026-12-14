import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 12b:8-9. Rava’s reading of Rabbi Yehuda prompts the comparison of time error with visible solar position.
MODEL: Measure positive separations in minutes with a strict three-hour limit. A recognizable east-west contrast blocks confusion. Apply the model only when the observer recognizes the contrast.
-/
namespace Talmud.TemporalErrorIntersection
open Catalog

def test (v w : Person) (c : Prop) (n : Nat) := v=«rava» ∧ w=«rabbi-yehudah-b-ilai» ∧ (n<180 ∧ ¬c)

theorem criterion (c : Prop) (n : Nat) (h : test «rava» «rabbi-yehudah-b-ilai» c n) :
    test «rava» «rabbi-yehudah-b-ilai» c (n+60) ↔ n<120 := by
  simp [test,«rava»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (c : Prop) (n : Nat) :
    test «rava» «rabbi-yehudah-b-ilai» False n ∧ ¬test «rava» «rabbi-yehudah-b-ilai» c n ↔ c ∧ n<180 := by
  simp [test,«rava»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.TemporalErrorIntersection
