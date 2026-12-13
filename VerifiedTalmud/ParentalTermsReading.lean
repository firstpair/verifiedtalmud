import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 48b:1. Rabbi Eliezer reads the parents literally and Rabbi Akiva reads the terms as religious attachment.
MODEL: Test the scope of two interpretations using literal kinship and prior worship independently.
-/
namespace Talmud.ParentalTermsReading
open Catalog

def test (v : Person) (k y : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ k ∨ v=«rabbi-akiva» ∧ y

theorem criterion (k y : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» k y ∨ test «rabbi-akiva» k y) ∧ ¬(test «rabbi-eliezer-b-hyrcanus» k y ∧ test «rabbi-akiva» k y) ↔ (k ↔ ¬y) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

theorem boundary (k y : Prop) (q : test «rabbi-eliezer-b-hyrcanus» k y) :
    (test «rabbi-eliezer-b-hyrcanus» k False ↔ test «rabbi-akiva» k y) ↔ y := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

end Talmud.ParentalTermsReading
