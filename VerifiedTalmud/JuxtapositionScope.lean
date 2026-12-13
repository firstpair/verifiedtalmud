import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 4a:4-9. Rav Yosef cites Rabbi Yehuda to distinguish Deuteronomy from general reliance on juxtaposition.
MODEL: Test the availability of this interpretive route alone, assuming an actual qualifying juxtaposition is needed.
-/
namespace Talmud.JuxtapositionScope
open Catalog

def test (v : Person) (general deuteronomy adjacent : Prop) := v=«rav-yosef-b-chiyya» ∧ adjacent ∧ (general ∨ deuteronomy)

theorem criterion (g a d : Prop) :
    test «rav-yosef-b-chiyya» g d a ∧ ¬test «rav-yosef-b-chiyya» g False a ↔ a ∧ d ∧ ¬g := by
  simp [test] at * <;> grind

theorem boundary (g a d : Prop) :
    (test «rav-yosef-b-chiyya» g d a ↔ test «rav-yosef-b-chiyya» (¬g) d a) ↔ ¬a ∨ d := by
  simp [test] at * <;> grind

end Talmud.JuxtapositionScope
