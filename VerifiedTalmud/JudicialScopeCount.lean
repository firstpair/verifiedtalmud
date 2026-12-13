import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 13b:16. Rabbi Shmuel bar Yitzhak limits the single-sanction principle to what is entrusted to the court.
MODEL: Separate judicial and nonjudicial counts for one offense, with t the total. This tests a ceiling alone, not an award.
-/
namespace Talmud.JudicialScopeCount
open Catalog

def test (v : Person) (j n t : Nat) := v=«rabbi-shmuel-b-yitzhak» ∧ (j≤1 ∧ j+n=t)

theorem criterion (j n t : Nat) (q : test «rabbi-shmuel-b-yitzhak» j n t) :
    t-1≤n ∧ n≤t := by
  simp [test] at * <;> grind

theorem boundary (j n t : Nat) (q : test «rabbi-shmuel-b-yitzhak» j n t) (h : 0<j) :
    ¬test «rabbi-shmuel-b-yitzhak» (j+1) n (t+1) ∧ test «rabbi-shmuel-b-yitzhak» j (n+1) (t+1) := by
  simp [test] at * <;> grind

end Talmud.JudicialScopeCount
