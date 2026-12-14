import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 2:11:5. Shmuel tears his garment for the teacher of one explanation in accordance with Rabbi Yose.
MODEL: Test a hypothetical minimum of distinct explanations sufficient to recognize instruction. Count the two keys as one interpretive lesson. No claim that other teaching was impossible.
-/
namespace Talmud.TwoKeysTeaching
open Catalog

def test (v w : Person) (k n : Nat) := v=«shmuel-(amora)» ∧ w=«rabbi-yose-b-chalafta» ∧ (0<k ∧ k≤n)

theorem criterion (k : Nat) (h : test «shmuel-(amora)» «rabbi-yose-b-chalafta» k 1) :
    k=1 ∧ ¬test «shmuel-(amora)» «rabbi-yose-b-chalafta» k 0 := by
  simp [test,«shmuel-(amora)»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (k n t : Nat) (h : test «shmuel-(amora)» «rabbi-yose-b-chalafta» k 1) :
    test «shmuel-(amora)» «rabbi-yose-b-chalafta» k (n-t) ↔ t<n := by
  simp [test,«shmuel-(amora)»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.TwoKeysTeaching
