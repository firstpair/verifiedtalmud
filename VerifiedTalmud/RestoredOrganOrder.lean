import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 56b:13. Rabbi Shmuel bar Rav Yitzḥak qualifies the case of unperforated organs by requiring that their order not be reversed.
MODEL: Within that case only, count places already restored and misplaced among them. Model successive batches of distinct places with additive mismatch counts.
-/
namespace Talmud.RestoredOrganOrder
open Catalog

def test (v : Person) (restored misplaced : Nat) := v=«rabbi-shmuel-b-yitzhak» ∧ misplaced≤restored ∧ misplaced=0

theorem criterion (a b c d : Nat) :
    test «rabbi-shmuel-b-yitzhak» (a+c) (b+d) ↔ test «rabbi-shmuel-b-yitzhak» a b ∧ test «rabbi-shmuel-b-yitzhak» c d := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Nat) (h : b≤a) (k : ¬test «rabbi-shmuel-b-yitzhak» a b) :
    ¬test «rabbi-shmuel-b-yitzhak» (a+c) (b+d) := by
  simp [test] at * <;> grind

end Talmud.RestoredOrganOrder
