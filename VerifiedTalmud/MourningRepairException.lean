import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 26b:14-17. Rabbi Zeira’s challenges distinguish permission to repair from ordinary time elapsed.
MODEL: Represent a normative permission adjusted by an early allowance for dignity or a continuing parental restriction. Compare the result to ordinary eligibility without assuming either changes the clock.
-/
namespace Talmud.MourningRepairException
open Catalog

def test (v : Person) (t e b : Prop) := v=«rav-zera» ∧ ((t ∨ e) ∧ ¬b)

theorem criterion (t e b : Prop) :
    test «rav-zera» t e b ∧ ¬t ↔ e ∧ ¬b ∧ ¬t := by
  simp [test] at * <;> grind

theorem boundary (t e b : Prop) :
    ¬test «rav-zera» t e b ∧ t ↔ b ∧ t := by
  simp [test] at * <;> grind

end Talmud.MourningRepairException
