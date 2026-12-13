import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 51a:12. Rabbi Yirmeya contrasts present bodily unity with eventual separation in the mixture dilemma.
MODEL: Represent two possible tests for distinctness. No determination of the unresolved question.
-/
namespace Talmud.CompositeIdentity
open Catalog

def test (v : Person) (future unified separates : Prop) := v=«rabbi-yirmeyah» ∧ ((future ∧ separates) ∨ (¬future ∧ ¬unified))

theorem gap (u s : Prop) :
    (test «rabbi-yirmeyah» True u s ∧ ¬test «rabbi-yirmeyah» False u s) ↔ u ∧ s := by
  simp [test] at * <;> grind

theorem agree (u s : Prop) :
    (test «rabbi-yirmeyah» True u s ↔ test «rabbi-yirmeyah» False u s) ↔ (s ↔ ¬u) := by
  simp [test] at * <;> grind

end Talmud.CompositeIdentity
