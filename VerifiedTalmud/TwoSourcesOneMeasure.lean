import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 72a:9-10. Akiva derives one quarter-log measure even across two sources from the plural persons and singular measure.
MODEL: Compare pooling with a single-source test in sixteenths of a log. Restrict to the stated ritual classification.
-/
namespace Talmud.TwoSourcesOneMeasure
open Catalog

def test (v : Person) (pool : Prop) (first second : Nat) := v=«rabbi-akiva» ∧ (4≤first ∨ 4≤second ∨ pool ∧ 4≤first+second)

theorem criterion (a b : Nat) :
    test «rabbi-akiva» True a b ∧ ¬test «rabbi-akiva» False a b ↔ a<4 ∧ b<4 ∧ 4-a≤b := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) (_h : a+b=4) :
    test «rabbi-akiva» True a b ∧ ¬test «rabbi-akiva» False a b ↔ 0<a ∧ 0<b := by
  simp [test] at * <;> grind

end Talmud.TwoSourcesOneMeasure
