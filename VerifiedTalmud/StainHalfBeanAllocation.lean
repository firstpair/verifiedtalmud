import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 52b:18-20. Rabbi Hanina ben Antigonos proposes assigning half a bean of the three to another cause.
MODEL: At exactly three beans use half-bean units. Test even the weak lower bound of a bean per day. The original also says and more, so meeting this lower bound is not asserted sufficient.
-/
namespace Talmud.StainHalfBeanAllocation
open Catalog

def test (v : Person) (a b c : Nat) := v=«rabbi-hanina-b-antigonos» ∧ (a+b+c=5)

theorem criterion (a b c : Nat) (h : test «rabbi-hanina-b-antigonos» a b c) :
    a<2 ∨ b<2 ∨ c<2 := by
  simp [test] at * <;> grind

theorem boundary (a b c : Nat) (h : test «rabbi-hanina-b-antigonos» a b c) :
    2≤a ∧ 2≤b ∧ 2≤c+1 ↔ a=2 ∧ b=2 ∧ c=1 := by
  simp [test] at * <;> grind

end Talmud.StainHalfBeanAllocation
