import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 100b:16-17. Rava infers the night of death from Rabbi’s inclusion of the night of burial by a comparison of legal levels.
MODEL: Test the explicit monotonicity premise that a rabbinic continuation cannot be stricter than its Torah counterpart.
-/
namespace Talmud.BurialNightHierarchy
open Catalog

def test (v : Person) (teacher : Person) (monotone burial death : Prop) := v=«rava» ∧ teacher=«rabi» ∧ (monotone → burial → death)

theorem criterion (m b : Prop) :
    (∀ d : Prop, test «rava» «rabi» m b d → d) ↔ m ∧ b := by
  constructor
  · intro h
    have := h False
    simp [test] at * <;> grind
  · simp [test] <;> grind

theorem boundary (m b : Prop) :
    test «rava» «rabi» m b False ∧ test «rava» «rabi» m b True ↔ ¬m ∨ ¬b := by
  simp [test,«rava»,«rabi»] at * <;> grind

end Talmud.BurialNightHierarchy
