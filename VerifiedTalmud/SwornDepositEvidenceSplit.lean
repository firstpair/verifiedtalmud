import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 105b:20-21. The resolution keeps the oath in both clauses and varies the evidence.
MODEL: Represent only the two described routes following denial. Use exclusive evidence scenarios, witness proof versus admission, and track the expressly listed grounds rather than all possible liabilities.
-/
namespace Talmud.SwornDepositEvidenceSplit
open Catalog

def test (s a t f : Prop) := (t ↔ s ∧ ¬a) ∧ (f ↔ s ∧ a)

theorem criterion (s a t f : Prop) (h : test s a t f) :
    (s ↔ t ∨ f) ∧ ¬(t ∧ f) := by
  simp [test] at * <;> grind

theorem boundary (s a t f : Prop) (h : test s a t f) :
    test s (¬a) f t ∧ (test s (¬a) t f ↔ ¬s) := by
  simp [test] at * <;> grind

end Talmud.SwornDepositEvidenceSplit
