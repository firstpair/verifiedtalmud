import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 2:11:4. The narrative about Rabbi Yohanan’s torn clothes leaves the motive uncertain between teacher and bad news.
MODEL: Treat the motives as possibilities accounting for the report. Neither is uniquely assigned and the validity of a delayed tear is not assumed.
-/
namespace Talmud.MourningMotiveUncertainty
open Catalog

def test (v : Person) (t b : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (t ∨ b)

theorem criterion (t b : Prop) (h : test «rabbi-yochanan-b-napacha» t b) :
    test «rabbi-yochanan-b-napacha» (¬t) b ∧ test «rabbi-yochanan-b-napacha» t (¬b) ↔ t ∧ b := by
  simp [test] at * <;> grind

theorem boundary (t b : Prop) (h : test «rabbi-yochanan-b-napacha» t b) :
    (t ↔ ¬b) ↔ ¬(t ∧ b) := by
  simp [test] at * <;> grind

end Talmud.MourningMotiveUncertainty
