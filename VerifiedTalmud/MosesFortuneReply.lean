import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 7a:25-28. The initial ancestral explanation given to Moses yields to one distinguishing complete from incomplete righteousness or wickedness.
MODEL: Compare prospering in the two four-case tables. Complete means complete within the person’s own class.
-/
namespace Talmud.MosesFortuneReply
open Catalog

def test (v : Person) (initial righteous parentGood complete : Prop) := v=«moses» ∧ ((initial ∧ parentGood) ∨ (¬initial ∧ (righteous ↔ complete)))

theorem criterion (r p c : Prop) :
    (test «moses» True r p c ↔ test «moses» False r p c) ↔ (p ↔ (r ↔ c)) := by
  simp [test] at * <;> grind

theorem boundary (r p c : Prop) :
    test «moses» False r p c ↔ ¬test «moses» False r (¬p) (¬c) := by
  simp [test] at * <;> grind

end Talmud.MosesFortuneReply
