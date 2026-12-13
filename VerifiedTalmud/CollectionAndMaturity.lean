import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 4:2:2. Rabbi Shimon ties the father’s acquisition to payment and the Sages to judicial appearance.
MODEL: Assume appearance no later than collection and compare each event strictly before majority.
-/
namespace Talmud.CollectionAndMaturity
open Catalog

def test (v : Person) (a c m : Nat) := v=«shimon-bar-yochai» ∧ (a≤c ∧ c<m)

theorem criterion (a c m : Nat) (q : a≤c) :
    a<m ∧ ¬test «shimon-bar-yochai» a c m ↔ a<m ∧ m≤c := by
  simp [test] at * <;> grind

theorem boundary (a c m k : Nat) (h : test «shimon-bar-yochai» a c m) :
    test «shimon-bar-yochai» a (c+k) m ↔ k<m-c := by
  simp [test] at * <;> grind

end Talmud.CollectionAndMaturity
