import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 13b:14. Abaye reports a one-on-one alteration while Rava allows one against all the other fingers.
MODEL: Compare the expressly described narrow pattern to the inclusive altered method. Assume one opposing digit and one to four supporting digits on the same hand. No claim about ordinary unaltered work.
-/
namespace Talmud.AlteredHuskingWidths
open Catalog

def test (v : Person) (s : Prop) (n : Nat) := s ∧ 1≤n ∧ (v=«abaye» ∧ n=1 ∨ v=«rava» ∧ n≤4)

theorem criterion (n : Nat) (s : Prop) :
    test «rava» s n ∧ ¬test «abaye» s n ↔ s ∧ 2≤n ∧ n≤4 := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (n m : Nat) (s : Prop) (q : test «abaye» s n) :
    test «rava» s (n+m) ↔ m≤3 := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.AlteredHuskingWidths
