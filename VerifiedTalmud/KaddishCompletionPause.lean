import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 39a:1. Rava calls for uninterrupted delivery and Rav Safra replies that the latter phrase completes the thought.
MODEL: Require completion in both readings and compare compliance with the two prescriptions, not prayer validity.
-/
namespace Talmud.KaddishCompletionPause
open Catalog

def test (v : Person) (c p : Prop) := v=«rava» ∧ c ∧ ¬p ∨ v=«rav-safra» ∧ c

theorem criterion (c p : Prop) :
    test «rav-safra» c p ∧ ¬test «rava» c p ↔ c ∧ p := by
  simp [test,«rava»,«rav-safra»] at * <;> grind

theorem boundary (c p : Prop) :
    (test «rava» c p ↔ test «rava» c (¬p)) ∧ (test «rav-safra» c p ↔ test «rav-safra» c (¬p)) ↔ ¬c := by
  simp [test,«rava»,«rav-safra»] at * <;> grind

end Talmud.KaddishCompletionPause
