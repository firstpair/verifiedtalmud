import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 111b:16-17. Rabbi Yose son of Rabbi Yehuda’s reading is explained through the case of even one cluster.
MODEL: For completed hired harvesting contrast the proposed single-cluster coverage with an additional minimum size. Hold nonpayment past the applicable deadline fixed.
-/
namespace Talmud.SingleClusterWage
open Catalog

def test (v : Person) (m n : Nat) := v=«rabbi-yose-b-yehudah» ∧ (0<n ∧ m≤n)

theorem criterion (m n : Nat) :
    test «rabbi-yose-b-yehudah» 1 n ∧ ¬test «rabbi-yose-b-yehudah» m n ↔ 0<n ∧ n<m := by
  simp [test] at * <;> grind

theorem boundary (m : Nat) (q : test «rabbi-yose-b-yehudah» m 1) (n : Nat) :
    test «rabbi-yose-b-yehudah» m n ↔ 0<n := by
  simp [test] at * <;> grind

end Talmud.SingleClusterWage
