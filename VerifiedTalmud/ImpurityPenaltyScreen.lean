import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 1:2:4. The argument attributed to Rabbi Eliezer ben Yaakov excludes terumah despite its severe penalty.
MODEL: Compare a coarse severity test accepting either death liability or excision with the excision and inadvertent offering analogy. No generation selected for the speaker.
-/
namespace Talmud.ImpurityPenaltyScreen
open Catalog

def test (d k s : Prop) := (d ∨ k) ∧ ¬(k ∧ s)

theorem criterion (d k s : Prop) :
    test d k s ↔ (d ∧ ¬k) ∨ (k ∧ ¬s) := by
  simp [test] at * <;> grind

theorem boundary (d s : Prop) :
    test d False s ∧ ¬test False False s ↔ d := by
  simp [test] at * <;> grind

end Talmud.ImpurityPenaltyScreen
