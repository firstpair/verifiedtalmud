import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 11b:8. Zeira asks whether an offering deemed valid also discharges its obligation.
MODEL: Test both answers as possible combinations of validity and discharge, with a further disagreement only over discharge.
-/
namespace Talmud.ValidityAndDischarge
open Catalog

def test (v : Person) (f d x : Prop) := v=«rav-zera» ∧ (f ∧ (d ↔ x))

theorem criterion (f d : Prop) :
    (test «rav-zera» f d True ∨ test «rav-zera» f d False) ↔ f := by
  simp [test] at * <;> grind

theorem boundary (f d x : Prop) (h : test «rav-zera» f d x) :
    ¬test «rav-zera» f d (¬x) ∧ test «rav-zera» f (¬d) (¬x) := by
  simp [test] at * <;> grind

end Talmud.ValidityAndDischarge
