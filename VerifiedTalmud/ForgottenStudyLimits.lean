import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 99b:3-5. Reish Lakish includes even one item forgotten. The discussion excludes compulsion and Rabbi Dostai excludes material too difficult to retain.
MODEL: Partition lost items into disjoint categories, counting difficulty separately only where not already forced. Track incidence rather than competing counts of prohibitions.
-/
namespace Talmud.ForgottenStudyLimits
open Catalog

def test (v : Person) (total forced difficult : Nat) := v=«rabbi-shimon-b-lakish» ∧ forced<total ∨ v=«rabbi-dostai-b-r-yannai» ∧ forced+difficult<total

theorem criterion (t f d : Nat) :
    test «rabbi-shimon-b-lakish» t f d ∧ ¬test «rabbi-dostai-b-r-yannai» t f d ↔ f<t ∧ t-f≤d := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-dostai-b-r-yannai»] at * <;> grind

theorem boundary (t f d a b c : Nat) (h : f+d≤t) (k : a+b≤c) :
    test «rabbi-dostai-b-r-yannai» (t+c) (f+a) (d+b) ↔ test «rabbi-dostai-b-r-yannai» t f d ∨ test «rabbi-dostai-b-r-yannai» c a b := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-dostai-b-r-yannai»] at * <;> grind

end Talmud.ForgottenStudyLimits
