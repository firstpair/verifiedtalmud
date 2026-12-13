import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 1:2:43. Rabbi Yohanan distinguishes Temple dedications and second tithe when the added fifth was omitted.
MODEL: Assume all principal is paid and compare full payment of the supplement against omission. Do not decide discharge of the remaining debt.
-/
namespace Talmud.RedemptionFifthOmission
open Catalog

def test (v : Person) (t f : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((t → f))

theorem criterion (t f : Prop) :
    test «rabbi-yochanan-b-napacha» t f ∧ ¬test «rabbi-yochanan-b-napacha» (¬t) f ↔ ¬t ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (t : Prop) :
    (test «rabbi-yochanan-b-napacha» t True ↔ test «rabbi-yochanan-b-napacha» t False) ↔ ¬t := by
  simp [test] at * <;> grind

end Talmud.RedemptionFifthOmission
