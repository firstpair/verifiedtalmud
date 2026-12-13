import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 5:6:10. Rabbi Meir and Rabbi Shimon apply misappropriation to blood while the Sages exclude it.
MODEL: Count otherwise qualifying uses of blood separately from an undisputed class, fixing independent occasions.
-/
namespace Talmud.BloodMisappropriationScope
open Catalog

def test (v w : Person) (b c n : Nat) := v=«rabbi-meir» ∧ w=«shimon-bar-yochai» ∧ (n=b+c)

theorem criterion (b c n : Nat) (h : test «rabbi-meir» «shimon-bar-yochai» b c n) :
    n-c=b ∧ (n=c ↔ b=0) := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (b c n k : Nat) (h : test «rabbi-meir» «shimon-bar-yochai» b c n) (q : k≤b) :
    test «rabbi-meir» «shimon-bar-yochai» (b-k) (c+k) n ∧ c+k=n ↔ k=b := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»] at * <;> grind

end Talmud.BloodMisappropriationScope
