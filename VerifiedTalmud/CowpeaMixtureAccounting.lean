import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 13b:7-10. Rabbi Shimon Shezuri relies on mixing seed beans from two rooting years, a premise contested by the Sages.
MODEL: Illustrate exact mixing with one tenth taken separately in proportion to each cohort. Use integral amounts and no rounding. Aggregate correctness alone need not ensure both cohort accounts balance.
-/
namespace Talmud.CowpeaMixtureAccounting
open Catalog

def test (v : Person) (a b x y : Nat) := v=«rabbi-shimon-shezuri» ∧ (10*x=a ∧ 10*y=b)

theorem criterion (a b x y : Nat) (q : test «rabbi-shimon-shezuri» a b x y) :
    10*(x+y)=a+b ∧ x≤a ∧ y≤b := by
  simp [test] at * <;> omega

theorem boundary (a b x y : Nat) (q : test «rabbi-shimon-shezuri» a b x y) (h : 0<y) :
    10*((x+1)+(y-1))=a+b ∧ ¬test «rabbi-shimon-shezuri» a b (x+1) (y-1) := by
  simp [test] at * <;> omega

end Talmud.CowpeaMixtureAccounting
