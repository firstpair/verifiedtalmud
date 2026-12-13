import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 29a:24-26. Rav requires designation of witnesses. The Mishnah distinguishes admission to a creditor from a report to others.
MODEL: Compare the two evidentiary conditions for an otherwise adequate admission. Do not adjudicate the underlying debt.
-/
namespace Talmud.DirectedAdmission
open Catalog

def test (v : Person) (creditor designated heard : Prop) := v=«rav» ∧ creditor ∧ designated ∧ heard

theorem criterion (c d h : Prop) :
    test «rav» c True h ∧ ¬test «rav» c d h ↔ c ∧ h ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (c d h : Prop) :
    test «rav» c d h ↔ test «rav» c True h ∧ test «rav» True d h := by
  simp [test] at * <;> grind

end Talmud.DirectedAdmission
