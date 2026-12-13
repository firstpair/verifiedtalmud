import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 2:1:22. Rav Hisda reconciles two reports by distinguishing the materials designated by color.
MODEL: Test whether a positive and a negative report can refer to the same class given his binary classification. The symbols concern reported permissions only.
-/
namespace Talmud.ConflictingNaphthaReports
open Catalog

def test (v : Person) (b p : Prop) := v=«rav-chisda» ∧ ((p ↔ b))

theorem criterion (b c : Prop) :
    test «rav-chisda» b True ∧ test «rav-chisda» c False ↔ b ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (b c p : Prop) (q : test «rav-chisda» b p) :
    (test «rav-chisda» c (¬p) ↔ ¬(b ↔ c)) ∧ (test «rav-chisda» c p ↔ (b ↔ c)) := by
  simp [test] at * <;> grind

end Talmud.ConflictingNaphthaReports
