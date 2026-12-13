import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 12b:4. Rabbi Meir identifies an intermediate age class between two anniversaries.
MODEL: Test membership alone with inclusive endpoints and ordered birth-date offsets, avoiding calendar-length assumptions.
-/
namespace Talmud.LimitedWindow
open Catalog

def test (v : Person) (first last day : Nat) := v=«rabbi-meir» ∧ first≤day ∧ day≤last

theorem convex (a b x y z : Nat) (h : test «rabbi-meir» a b x) (k : test «rabbi-meir» a b z) (p : x≤y) (q : y≤z) :
    test «rabbi-meir» a b y := by
  simp [test] at * <;> omega

theorem exit (a b x n : Nat) (h : test «rabbi-meir» a b x) :
    ¬test «rabbi-meir» a b (x+n) ↔ b-x<n := by
  simp [test] at * <;> omega

end Talmud.LimitedWindow
