import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 116b:7-8. Rav Huna requires payment on the uncertain reply while Rav Nahman’s exemption is distinguished from an oath case.
MODEL: A fixed claim met with uncertainty, treating an outstanding oath issue as the stated exception to Rav Nahman’s ordinary position.
-/
namespace Talmud.UncertainDebtOath
open Catalog

def test (v : Person) (o p : Prop) := (v=«rav-huna» ∧ p) ∨ (v=«rav-nachman-b-yaakov» ∧ (p ↔ o))

theorem criterion (o p : Prop) :
    test «rav-huna» o p ∧ test «rav-nachman-b-yaakov» o p ↔ o ∧ p := by
  simp [test,«rav-huna»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (o p : Prop) (h : test «rav-nachman-b-yaakov» o p) :
    (test «rav-huna» o (¬p) ↔ ¬o) ∧ test «rav-nachman-b-yaakov» (¬o) (¬p) := by
  simp [test,«rav-huna»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.UncertainDebtOath
