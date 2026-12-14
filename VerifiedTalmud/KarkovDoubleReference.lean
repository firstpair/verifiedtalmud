import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 62a:11-12. Rav Nahman bar Yitzhak resolves apparently conflicting locations by distinguishing two referents of karkov.
MODEL: Model positions by distance below the top. Fix the walkway at the top and require a distinct decorative feature below, without converting the text’s dimensions into exact construction plans.
-/
namespace Talmud.KarkovDoubleReference
open Catalog

def test (v : Person) (t d s : Nat) := v=«rav-nahman-b-yitzhak» ∧ (t=0 ∧ t<d ∧ d≤s)

theorem criterion (t d s : Nat) (h : test «rav-nahman-b-yitzhak» t d s) :
    s>0 ∧ ¬test «rav-nahman-b-yitzhak» d d s ∧ ¬test «rav-nahman-b-yitzhak» d t s := by
  simp [test] at * <;> grind

theorem boundary (t d s : Nat) (h : test «rav-nahman-b-yitzhak» t d s) :
    test «rav-nahman-b-yitzhak» t (d+1) s ↔ d<s := by
  simp [test] at * <;> grind

end Talmud.KarkovDoubleReference
