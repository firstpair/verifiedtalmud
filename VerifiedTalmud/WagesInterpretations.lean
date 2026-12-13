import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 112a:2. Rav Huna and Rav Ḥisda differ on whose life the warning concerns. The passage leaves the assignments unlabelled.
MODEL: The proposition attached to each speaker denotes the laborer reading, with the other option the employer.
-/
namespace Talmud.WagesInterpretations
open Catalog

def test (v : Person) (partner : Person) (first second : Prop) := v=«rav-huna» ∧ partner=«rav-chisda» ∧ ¬(first ↔ second)

theorem symmetry (a b : Prop) :
    test «rav-huna» «rav-chisda» a b ↔ test «rav-huna» «rav-chisda» b a := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

theorem unique (a b c : Prop) (h : test «rav-huna» «rav-chisda» a b) (k : test «rav-huna» «rav-chisda» a c) :
    b ↔ c := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

end Talmud.WagesInterpretations
