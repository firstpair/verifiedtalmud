import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 10b:12. Eleazar’s list seems to duplicate moving away and atoning. The response distinguishes decrees from sins.
MODEL: Compare coverage of the two targets under a duplicate reading and the answer assigning separate objects.
-/
namespace Talmud.AltarInterpretationDistinction
open Catalog

def test (v : Person) (distinctTargets decree sin : Prop) := v=«rabbi-elazar-b-pedat» ∧ sin ∧ (distinctTargets → decree)

theorem criterion (d s : Prop) :
    test «rabbi-elazar-b-pedat» False d s ∧ ¬test «rabbi-elazar-b-pedat» True d s ↔ s ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (d s : Prop) :
    test «rabbi-elazar-b-pedat» True d s ↔ test «rabbi-elazar-b-pedat» False d s ∧ test «rabbi-elazar-b-pedat» False s d := by
  simp [test] at * <;> grind

end Talmud.AltarInterpretationDistinction
