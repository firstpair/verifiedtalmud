import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 114a:11-13. Reish Lakish explains Rabbi Shimon’s position by the contrast between Gilgal and the later period of Shiloh.
MODEL: Test the timing analogy for obligatory offerings only. Represent the transition by one abstract date.
-/
namespace Talmud.GilgalDelay
open Catalog

def test (v : Person) (authority : Person) (transition now : Nat) := v=«rabbi-shimon-b-lakish» ∧ authority=«shimon-bar-yochai» ∧ now<transition

theorem window (t n k : Nat)  :
    ¬test «rabbi-shimon-b-lakish» «shimon-bar-yochai» t (n+k) ↔ t-n≤k := by
  simp [test,«rabbi-shimon-b-lakish»,«shimon-bar-yochai»] at * <;> omega

theorem comparison (a b n : Nat) :
    (test «rabbi-shimon-b-lakish» «shimon-bar-yochai» a n ∧ ¬test «rabbi-shimon-b-lakish» «shimon-bar-yochai» b n) ↔ b≤n ∧ n<a := by
  simp [test,«rabbi-shimon-b-lakish»,«shimon-bar-yochai»] at * <;> omega

end Talmud.GilgalDelay
