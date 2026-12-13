import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 75b:2. Shmuel excludes a condition from Heaven from the marriage bar. Rava explains the wording.
MODEL: Test this ground alone for an otherwise eligible applicant. The origin remains a separate premise.
-/
namespace Talmud.OriginOfImpediment
open Catalog

def test (v : Person) (condition heavenly : Prop) := v=«shmuel-(amora)» ∧ ¬(condition ∧ ¬heavenly)

theorem criterion (c h : Prop) :
    test «shmuel-(amora)» c h ∧ ¬test «shmuel-(amora)» c False ↔ c ∧ h := by
  simp [test] at * <;> grind

theorem boundary (c h : Prop) :
    (test «shmuel-(amora)» c h ↔ test «shmuel-(amora)» c (¬h)) ↔ ¬c := by
  simp [test] at * <;> grind

end Talmud.OriginOfImpediment
