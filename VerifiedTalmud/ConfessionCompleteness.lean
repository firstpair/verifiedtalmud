import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 8:7:9. Rabbi Akiva disputes the requirement to detail each action. He reads the mention of gold as explanatory.
MODEL: Test sufficiency on this issue alone in an otherwise complete confession. Count distinct actual acts detailed and never infer that detail is forbidden.
-/
namespace Talmud.ConfessionCompleteness
open Catalog

def test (v : Person) (strict : Prop) (acts detailed : Nat) := v=«rabbi-akiva» ∧ detailed≤acts ∧ (strict → detailed=acts)

theorem criterion (a d : Nat) :
    test «rabbi-akiva» False a d ∧ ¬test «rabbi-akiva» True a d ↔ d<a := by
  simp [test] at * <;> grind

theorem boundary (a d k : Nat) (h : test «rabbi-akiva» False a d) :
    test «rabbi-akiva» True a (d+k) ↔ k=a-d := by
  simp [test] at * <;> grind

end Talmud.ConfessionCompleteness
