import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 4:3:3. Rabbi Akiva corrects the Egyptian convert’s proposed marriage for his son by requiring three generations on both sides.
MODEL: Count each convert as generation one and add one on each parental side for the child. Test only the stated ancestry threshold.
-/
namespace Talmud.EgyptianTwoLineages
open Catalog

def test (v : Person) (f m : Nat) := v=«rabbi-akiva» ∧ (3≤f+1 ∧ 3≤m+1)

theorem criterion (f m : Nat) :
    test «rabbi-akiva» f (m+1) ∧ ¬test «rabbi-akiva» f m ↔ 2≤f ∧ m=1 := by
  simp [test] at * <;> grind

theorem boundary (f m k : Nat) :
    test «rabbi-akiva» (f+k) (m+k) ↔ 2-min f m≤k := by
  simp [test] at * <;> omega

end Talmud.EgyptianTwoLineages
