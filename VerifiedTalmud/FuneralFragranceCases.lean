import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 8:6:7. Rabbi Yose ben Hanina distinguishes the placement of lamp and spices in front from their position above the bier.
MODEL: Use exclusive positions for each and test eligibility for separate blessings on this ground alone.
-/
namespace Talmud.FuneralFragranceCases
open Catalog

def test (v : Person) (l a : Prop) := v=«rabbi-yose-b-chanina» ∧ (l ∧ a)

theorem criterion (l a : Prop) :
    ¬test «rabbi-yose-b-chanina» l a ∧ ¬test «rabbi-yose-b-chanina» (¬l) (¬a) ↔ (l ↔ ¬a) := by
  simp [test] at * <;> grind

theorem boundary (l a : Prop) :
    ¬test «rabbi-yose-b-chanina» l a ∧ test «rabbi-yose-b-chanina» True a ↔ ¬l ∧ a := by
  simp [test] at * <;> grind

end Talmud.FuneralFragranceCases
