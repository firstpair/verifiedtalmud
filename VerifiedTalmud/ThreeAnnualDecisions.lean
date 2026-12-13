import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 12a:9. Rabbi Shimon cites Rabbi Akiva’s calculations. The reply distinguishes separate timely decisions of the court.
MODEL: Represent three consecutive target years, separate from when the advance work occurred. No inference of three enacted leap years.
-/
namespace Talmud.ThreeAnnualDecisions
open Catalog

def test (v : Person) (planner : Person) (start first second third : Nat) := v=«shimon-bar-yochai» ∧ planner=«rabbi-akiva» ∧ first=start ∧ second=start+1 ∧ third=start+2

theorem span (s a b c : Nat) (h : test «shimon-bar-yochai» «rabbi-akiva» s a b c) :
    a<b ∧ b<c ∧ c-a=2 := by
  simp [test,«rabbi-akiva»,«shimon-bar-yochai»] at * <;> omega

theorem recover (s a b c : Nat) (h : test «shimon-bar-yochai» «rabbi-akiva» s a b c) (d : Nat) :
    test «shimon-bar-yochai» «rabbi-akiva» s a d c ↔ d=b := by
  simp [test,«rabbi-akiva»,«shimon-bar-yochai»] at * <;> omega

end Talmud.ThreeAnnualDecisions
