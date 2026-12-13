import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 8:6:1-2. The derivation includes widowers and widows while excluding marriage to one’s former wife.
MODEL: Test only the new-spouse condition for otherwise qualifying pairs. The separate inference of the bare Rabbi Yose remains outside the test.
-/
namespace Talmud.BetrothalNovelty
open Catalog

def qualifying (first widow former total n : Nat) := total=first+widow+former ∧ n=first+widow

theorem criterion (f w x t n : Nat) (h : qualifying f w x t n) :
    n>f ∧ n<t ↔ w>0 ∧ x>0 := by
  simp [qualifying] at * <;> grind

theorem boundary (f w x t n : Nat) (k : Nat) (h : qualifying f w x t n) (r : k≤w) :
    qualifying f (w-k) (x+k) t (n-k) := by
  simp [qualifying] at * <;> grind

end Talmud.BetrothalNovelty
