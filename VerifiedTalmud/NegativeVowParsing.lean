import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 13a:9-12. The apparent conflict in Rabbi Meir’s formulation is answered by separating negative wording from affirmative dedication.
MODEL: Track direct dedication, separate negation of dedication, and the rejected proposal to infer dedication from an opposite formulation.
-/
namespace Talmud.NegativeVowParsing
open Catalog

def test (v : Person) (a n i : Prop) := v=«rabbi-meir» ∧ ((a ∧ ¬n) ∨ (n ∧ i))

theorem criterion (a n : Prop) :
    test «rabbi-meir» a n True ∧ ¬test «rabbi-meir» a n False ↔ n := by
  simp [test] at * <;> grind

theorem boundary (a n i : Prop) (h : test «rabbi-meir» a n i) (q : ¬i) :
    a ∧ ¬n ∧ test «rabbi-meir» a n True := by
  simp [test] at * <;> grind

end Talmud.NegativeVowParsing
