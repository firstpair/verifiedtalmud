import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 7a:12. Rav Nahman bar Yitzhak compares minor scholars to small sticks that kindle large wood, illustrated by Rabbi Hanina’s comparison.
MODEL: For the illustration represent learning from teachers, peers and pupils by natural scores. Read most of all as exceeding each group separately, not necessarily their sum.
-/
namespace Talmud.SmallWoodLearningOrder
open Catalog

def test (v : Person) (t p s : Nat) := v=«rav-nahman-b-yitzhak» ∧ (t<p ∧ p<s)

theorem criterion (t p s : Nat) (h : test «rav-nahman-b-yitzhak» t p s) :
    t+2≤s ∧ 2*t+3≤p+s := by
  simp [test] at * <;> omega

theorem boundary (t : Nat) :
    test «rav-nahman-b-yitzhak» (t+1) (t+2) (t+3) ∧ t+3≤(t+1)+(t+2) := by
  simp [test] at * <;> omega

end Talmud.SmallWoodLearningOrder
