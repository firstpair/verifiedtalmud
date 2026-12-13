import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 34b:10-12. Rabbi Meir transfers daylight and sight requirements, but the verse specifying one priest blocks transfer of panel size.
MODEL: Compare a one-priest minimum to a three-person civil panel, keeping all shared eligibility requirements fixed.
-/
namespace Talmud.DisputeAnalogy
open Catalog

def test (v : Person) (n : Nat) (eligible : Prop) := v=«rabbi-meir» ∧ eligible ∧ 1≤n

theorem obstruction (n : Nat) (q : Prop) :
    test «rabbi-meir» n q ∧ ¬(q ∧ 3≤n) ↔ q ∧ (n=1 ∨ n=2) := by
  simp [test] at * <;> grind

theorem recovery (n : Nat) (q : Prop) (h : test «rabbi-meir» n q) :
    3≤n+2 ∧ (3≤n+1 ↔ 1<n) := by
  simp [test] at * <;> omega

end Talmud.DisputeAnalogy
