import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 45b:11-14. Rabbi Meir transfers the higher care requirement while Rabbi Yehuda restricts the reduction to a forewarned ox.
MODEL: Order the compared levels as none, reduced, and superior, with higher numbers satisfying lower thresholds.
-/
namespace Talmud.OrdinaryCareInversion
open Catalog

def test (v : Person) (m : Prop) (n : Nat) := v=«rabbi-meir» ∧ 2≤n ∨ v=«rabbi-yehudah-b-ilai» ∧ (2≤n ∨ m ∧ 1≤n)

theorem criterion (m : Prop) (n : Nat) :
    test «rabbi-yehudah-b-ilai» m n ∧ ¬test «rabbi-meir» m n ↔ m ∧ n=1 := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (n : Nat) :
    test «rabbi-meir» False n ↔ test «rabbi-yehudah-b-ilai» False n ∧ test «rabbi-yehudah-b-ilai» True n := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.OrdinaryCareInversion
