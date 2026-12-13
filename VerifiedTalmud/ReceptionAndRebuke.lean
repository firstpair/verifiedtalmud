import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 65b:6. Rabbi Elazar son of Rabbi Shimon pairs saying what will be heard with withholding what will not.
MODEL: Model compliance for one utterance under a known reception forecast, without grading the strength of the duty.
-/
namespace Talmud.ReceptionAndRebuke
open Catalog

def test (v : Person) (h s : Prop) := v=«rabbi-elazar-b-shimon» ∧ ((h → s) ∧ (¬h → ¬s))

theorem criterion (h s u : Prop) (a : test «rabbi-elazar-b-shimon» h s) (b : test «rabbi-elazar-b-shimon» h u) :
    s ↔ u := by
  simp [test] at * <;> grind

theorem boundary (h s : Prop) :
    test «rabbi-elazar-b-shimon» h s ↔ ¬test «rabbi-elazar-b-shimon» (¬h) s := by
  simp [test] at * <;> grind

end Talmud.ReceptionAndRebuke
