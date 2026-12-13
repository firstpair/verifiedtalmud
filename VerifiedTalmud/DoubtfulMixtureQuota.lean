import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 1:3:18. Rabbi Yose ben Abun reports a qualification about doubtful mixtures excluding exactly five quarters.
MODEL: Use integral quarter-qab units and compare with a non-strict minimum only for this category.
-/
namespace Talmud.DoubtfulMixtureQuota
open Catalog

def test (v : Person) (n : Nat) := v=«rebbi-yose-b-rebbu-abun» ∧ (5<n)

theorem criterion (n : Nat) :
    5≤n ∧ ¬test «rebbi-yose-b-rebbu-abun» n ↔ n=5 := by
  simp [test] at * <;> grind

theorem boundary (n k : Nat) (h : ¬test «rebbi-yose-b-rebbu-abun» n) :
    test «rebbi-yose-b-rebbu-abun» (n+k) ↔ 5-n<k := by
  simp [test] at * <;> grind

end Talmud.DoubtfulMixtureQuota
