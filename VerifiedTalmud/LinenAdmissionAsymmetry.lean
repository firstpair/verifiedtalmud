import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 3:4:5. The linen and denar exchange receives an asymmetric reading, followed by Rabbi Jacob bar Aha’s qualification.
MODEL: Let d and l denote admissions of the debt and linen respectively. On the reported no-offset reasoning, either a substantive reading s or procedural concern p could explain a denar order. Test the alternatives without treating the English gloss of the final clause as exclusive.
-/
namespace Talmud.LinenAdmissionAsymmetry
open Catalog

def test (v : Person) (d l s p : Prop) := v=«rabbi-yaakov-b-acha» ∧ (d ∧ ¬l ∧ (s ∨ p))

theorem criterion (d l p : Prop) (h : test «rabbi-yaakov-b-acha» d l False p) :
    p ∧ test «rabbi-yaakov-b-acha» d l True False ∧ ¬test «rabbi-yaakov-b-acha» l d True p := by
  simp [test] at * <;> grind

theorem boundary (d l : Prop) :
    test «rabbi-yaakov-b-acha» d l True False ∧ test «rabbi-yaakov-b-acha» d l False True ↔ d ∧ ¬l := by
  simp [test] at * <;> grind

end Talmud.LinenAdmissionAsymmetry
