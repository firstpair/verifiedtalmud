import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 1:3:11. Rabbi Yohanan and Rav Hisda restrict the dispute to an uncertain source of sustenance.
MODEL: Old and young denote certainty. Each of two permissibility decisions must respect both known cases.
-/
namespace Talmud.LayeredVineEvidence
open Catalog

def test (v w : Person) (o y a b : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rav-chisda» ∧ ((o → a ∧ b) ∧ (y → ¬a ∧ ¬b))

theorem criterion (o y : Prop) :
    test «rabbi-yochanan-b-napacha» «rav-chisda» o y True False ↔ ¬o ∧ ¬y := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-chisda»] at * <;> grind

theorem boundary (o y a b : Prop) (h : test «rabbi-yochanan-b-napacha» «rav-chisda» o y a b) :
    (test «rabbi-yochanan-b-napacha» «rav-chisda» o y (¬a) (¬b) ↔ ¬o ∧ ¬y) ∧ ¬(o ∧ y) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-chisda»] at * <;> grind

end Talmud.LayeredVineEvidence
