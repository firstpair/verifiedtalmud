import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 1:5:4. The Mishnah’s white bird and Rabbi Ḥiyya’s unspecified bird block different hypothetical overreadings.
MODEL: Represent the two explicitly rejected extrapolations as barriers to retaining each respective counterexample, without deciding the final question.
-/
namespace Talmud.ComplementaryCockReports
open Catalog

def test (v : Person) (m c u w : Prop) := v=«rabbi-chiyya» ∧ ((m → ¬w) ∧ (c → ¬u))

theorem criterion (m c u w : Prop) (h : test «rabbi-chiyya» m c u w) (q : u ∨ w) :
    ¬(m ∧ c) := by
  simp [test] at * <;> grind

theorem boundary (u w : Prop) :
    test «rabbi-chiyya» True False u w ∧ ¬test «rabbi-chiyya» True True u w ↔ u ∧ ¬w := by
  simp [test] at * <;> grind

end Talmud.ComplementaryCockReports
