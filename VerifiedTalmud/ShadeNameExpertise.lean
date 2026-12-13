import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 6a:3-4. Rabbi Akiva answers the proposal to compress four shades to one threshold by invoking expertise in the names.
MODEL: Count recognized appearances and mastered names separately, requiring full coverage of both sets. No diagnostic rule.
-/
namespace Talmud.ShadeNameExpertise
open Catalog

def test (v : Person) (a n : Nat) := v=«rabbi-akiva» ∧ (a=4 ∧ n=4)

theorem criterion (a n : Nat) (h : a≤4) (k : n≤4) :
    test «rabbi-akiva» a n ↔ a+n=8 := by
  simp [test] at * <;> grind

theorem boundary (a n : Nat) (h : a≤4) (k : n≤4) (q : a+n=7) :
    ¬test «rabbi-akiva» a n ∧ (a=4 ↔ n=3) := by
  simp [test] at * <;> grind

end Talmud.ShadeNameExpertise
