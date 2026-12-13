import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 60b:7. Rava locates the equality of good and bad news in joyful acceptance while the formulas differ.
MODEL: Consider two news categories and their two corresponding formulas, testing both the correct wording and the common response.
-/
namespace Talmud.BlessingAttitude
open Catalog

def test (v : Person) (good goodFormula joyful : Prop) := v=«rava» ∧ (good ↔ goodFormula) ∧ joyful

theorem criterion (g f j p : Prop) (_h : test «rava» g f j) :
    test «rava» (¬g) p j ↔ ¬(f ↔ p) := by
  simp [test] at * <;> grind

theorem boundary (g j : Prop) :
    (∃ f, test «rava» g f j) ↔ j := by
  constructor
  · rintro ⟨f,h⟩
    exact h.2.2
  · intro h
    exact ⟨g,by simp [test,h]⟩

end Talmud.BlessingAttitude
