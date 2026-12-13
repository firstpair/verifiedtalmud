import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 113b:1-2. The transmitted rule through Rav Huna requires a continuous step and Rava objects that neither alternative works.
MODEL: Test Rava’s necessity argument where both a detour and passage through the water are unacceptable.
-/
namespace Talmud.CanalCrossingAlternatives
open Catalog

def test (v : Person) (s d w : Prop) := v=«rav-huna» ∧ s ∨ v=«rava» ∧ (s ∨ (¬d ∧ ¬w))

theorem criterion (s d w : Prop) :
    test «rava» s d w ∧ ¬test «rav-huna» s d w ↔ ¬s ∧ ¬d ∧ ¬w := by
  simp [test,«rav-huna»,«rava»] at * <;> grind

theorem boundary (s d w : Prop) :
    (test «rav-huna» s d w ↔ test «rava» s d w) ↔ s ∨ d ∨ w := by
  simp [test,«rav-huna»,«rava»] at * <;> grind

end Talmud.CanalCrossingAlternatives
