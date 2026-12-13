import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 2:5:1-2. Rabbi Shmuel bar Rav Yitzḥak restricts the analogy to a fixed offering. The Mishnah groups positive and negative commandments by subject.
MODEL: Test the explanatory match to the contrast in this Mishnah only. Assume other liability conditions.
-/
namespace Talmud.FixedOfferingSubject
open Catalog

def test (v : Person) (templeFixed otherFixed temple : Prop) := v=«rabbi-shmuel-b-yitzhak» ∧ (temple ∧ templeFixed ∨ ¬temple ∧ otherFixed)

theorem criterion (t o : Prop) :
    ¬test «rabbi-shmuel-b-yitzhak» t o True ∧ test «rabbi-shmuel-b-yitzhak» t o False ↔ ¬t ∧ o := by
  simp [test] at * <;> grind

theorem boundary (t o : Prop) :
    (test «rabbi-shmuel-b-yitzhak» t o True ↔ test «rabbi-shmuel-b-yitzhak» t o False) ↔ (t ↔ o) := by
  simp [test] at * <;> grind

end Talmud.FixedOfferingSubject
