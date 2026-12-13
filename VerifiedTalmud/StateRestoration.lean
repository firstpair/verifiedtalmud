import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 21a:8-9. Rava resolves Abaye’s challenge by distinguishing reversible from irreversible changes.
MODEL: Compare the two transformations in the answer. Do not extend the criterion beyond the cited material.
-/
namespace Talmud.StateRestoration
open Catalog

def test (v : Person) (reversible liable : Prop) := v=«rava» ∧ (reversible ↔ liable)

theorem opposite (a b c d : Prop) (h : test «rava» a b) (k : test «rava» c d) :
    ¬(b ↔ d) ↔ ¬(a ↔ c) := by
  simp [test] at * <;> grind

theorem uniform (a b : Prop) :
    ¬(test «rava» True a ∧ test «rava» False a) ∧ (test «rava» True a ∧ test «rava» False b ↔ a ∧ ¬b) := by
  simp [test] at * <;> grind

end Talmud.StateRestoration
