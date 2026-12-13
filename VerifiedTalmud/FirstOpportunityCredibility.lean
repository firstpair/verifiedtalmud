import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 54b:7-9. Abaye invokes present control and Rava distinguishes silence at a prior meeting.
MODEL: Apply each account to the contested statement of the worker. Let c denote current control and n the number of earlier silent encounters. Compare the stated reasons without extending to unrelated witnesses.
-/
namespace Talmud.FirstOpportunityCredibility
open Catalog

def test (v : Person) (c : Prop) (n : Nat) := (v=«abaye» ∧ c) ∨ (v=«rava» ∧ n=0)

theorem criterion (c : Prop) (n : Nat) :
    (test «abaye» c n ↔ test «rava» c n) ↔ ((c ∧ n=0) ∨ (¬c ∧ 0<n)) := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (c : Prop) (n : Nat) (q : test «abaye» c n ↔ test «rava» c n) :
    (¬(test «abaye» c (n+1) ↔ test «rava» c (n+1))) ↔ c ∧ n=0 := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.FirstOpportunityCredibility
