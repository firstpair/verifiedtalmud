import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 62a:14-15. Rabbi Meir considers even one Jewish resident sufficient while Rabbi Eliezer ben Yaakov requires a mutually restricting pair.
MODEL: Use two as a lower bound only with independent mutual restriction. The comparison concerns these clauses alone.
-/
namespace Talmud.CourtyardMutualThreshold
open Catalog

def test (v : Person) (r j : Prop) (n : Nat) := v=«rabbi-meir» ∧ (((r ∧ 0<n) ∨ (¬r ∧ 2≤n ∧ j)))

theorem criterion (j : Prop) (n : Nat) :
    test «rabbi-meir» True j n ∧ ¬test «rabbi-meir» False j n ↔ n=1 ∨ (2≤n ∧ ¬j) := by
  simp [test] at * <;> grind

theorem boundary (j : Prop) (n : Nat) :
    ¬test «rabbi-meir» False j n ∧ test «rabbi-meir» False j (n+1) ↔ n=1 ∧ j := by
  simp [test] at * <;> grind

end Talmud.CourtyardMutualThreshold
