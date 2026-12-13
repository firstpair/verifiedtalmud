import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 2:9:5. Rabbi Yehoshua ben Levi’s reception of the family is read as accepting a witness who is both a minor and related.
MODEL: Compare separate exceptions with a joint exception for the described testimony, conditional on all other requirements.
-/
namespace Talmud.CombinedWitnessException
open Catalog

def test (v : Person) (m r j c : Prop) := v=«rabbi-yehoshua-b-levi» ∧ (c ∧ (j ∨ ¬m ∨ ¬r))

theorem criterion (m r c : Prop) :
    test «rabbi-yehoshua-b-levi» m r True c ∧ ¬test «rabbi-yehoshua-b-levi» m r False c ↔ m ∧ r ∧ c := by
  simp [test] at * <;> grind

theorem boundary (m r j : Prop) (h : test «rabbi-yehoshua-b-levi» m r j True) (q : m ∧ r) :
    j ∧ ¬test «rabbi-yehoshua-b-levi» m r False True := by
  simp [test] at * <;> grind

end Talmud.CombinedWitnessException
