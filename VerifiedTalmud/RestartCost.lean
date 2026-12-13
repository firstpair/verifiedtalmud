import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 61a:7-11. Rabbi Meir’s single offering reading requires restarting the interrupted stage. Rabbi Shimon resumes at the interruption. Completed stages stand.
MODEL: Count further presentations for one interrupted stage alone, including the completed-stage boundary.
-/
namespace Talmud.RestartCost
open Catalog

def test (v : Person) (total done : Nat) := if v=«rabbi-meir» ∧ done<total then total else total-done

theorem increment (n d : Nat) (h : d<n) :
    test «rabbi-meir» n d-test «shimon-bar-yochai» n d=d := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»] at * <;> grind

theorem agreement (n d : Nat) (h : d≤n) :
    test «rabbi-meir» n d=test «shimon-bar-yochai» n d ↔ d=0 ∨ d=n := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»] at * <;> grind

end Talmud.RestartCost
