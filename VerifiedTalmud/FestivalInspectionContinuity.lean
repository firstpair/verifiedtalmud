import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Moed Katan 1:5:2. Rabbi Akiva retains the original case and the Sages restart assessment. Rabbi Yoḥanan identifies festival eve as the point of difference.
MODEL: Model the difference between retaining the old status and releasing it while assessment of a new case waits, assuming both ultimately meet the stated criterion.
-/
namespace Talmud.FestivalInspectionContinuity
open Catalog

def test (v : Person) (c e n : Prop) := v=«rabbi-akiva» ∧ ((c ∧ e) ∨ (¬e ∧ n))

theorem criterion (e n : Prop) :
    test «rabbi-akiva» True e n ∧ ¬test «rabbi-akiva» False e n ↔ e := by
  simp [test] at * <;> grind

theorem boundary (c e : Prop) :
    test «rabbi-akiva» c e True ∧ ¬test «rabbi-akiva» c e False ↔ ¬e := by
  simp [test] at * <;> grind

end Talmud.FestivalInspectionContinuity
