import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 61b:5. Eliezer explains both clauses by contrasting those who prize life more and those who prize wealth more.
MODEL: Use ordinal preference ranks. Count a clause as reaching the greater commitment when its object is at least as valued. Equal ranks are a model boundary.
-/
namespace Talmud.SoulAndMightCoverage
open Catalog

def test (v : Person) (lifeClause wealthClause : Prop) (life wealth : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (lifeClause ∧ wealth≤life ∨ wealthClause ∧ life≤wealth)

theorem criterion (l w : Prop) :
    (∀ a b, test «rabbi-eliezer-b-hyrcanus» l w a b) ↔ l ∧ w := by
  constructor
  · intro h
    have a := h 1 0
    have b := h 0 1
    simp [test] at * <;> grind
  · intro h a b
    simp [test] at * <;> grind

theorem boundary (a b : Nat) :
    test «rabbi-eliezer-b-hyrcanus» True False a b ∧ test «rabbi-eliezer-b-hyrcanus» False True a b ↔ a=b := by
  simp [test] at * <;> grind

end Talmud.SoulAndMightCoverage
