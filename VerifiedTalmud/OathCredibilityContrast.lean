import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 85a:9-11. Rava distinguishes personal confidence in Rav Ḥisda’s daughter from Rav Pappa’s uncorroborated document report.
MODEL: Test the evidential obstacle Rava cites, assuming independent corroboration overcomes it. The two procedural remedies are distinct.
-/
namespace Talmud.OathCredibilityContrast
open Catalog

def test (v : Person) (witness : Person) (trusted corroborated : Prop) := v=«rava» ∧ witness=«rav-pappa» ∧ (trusted ∨ corroborated)

theorem criterion (t c : Prop) :
    test «rava» «rav-pappa» t c ∧ ¬test «rava» «rav-pappa» False c ↔ t ∧ ¬c := by
  simp [test,«rava»,«rav-pappa»] at * <;> grind

theorem boundary (t : Prop) :
    (∀ c : Prop, test «rava» «rav-pappa» t c) ↔ t := by
  constructor
  · intro h
    simpa [test] using h False
  · intro h c
    simp [test,h]

end Talmud.OathCredibilityContrast
