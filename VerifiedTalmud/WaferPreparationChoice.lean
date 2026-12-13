import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 41a:12. Rabbi Meir and Rabbi Yose both accept a soaked wafer but differ over a cooked wafer still intact.
MODEL: Select one preparation and assume an ordinary recognizable wafer in the soaked branch. The intact flag in the cooked branch excludes dissolution.
-/
namespace Talmud.WaferPreparationChoice
open Catalog

def test (v : Person) (b r i : Prop) := (b ∨ r) ∧ ¬(b ∧ r) ∧ (v=«rabbi-meir» ∧ (r ∨ i) ∨ v=«rabbi-yose-b-chalafta» ∧ r)

theorem criterion (b r i : Prop) :
    test «rabbi-meir» b r i ∧ ¬test «rabbi-yose-b-chalafta» b r i ↔ b ∧ ¬r ∧ i := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (b r i : Prop) :
    test «rabbi-meir» b r i ∧ test «rabbi-meir» b r (¬i) ↔ test «rabbi-yose-b-chalafta» b r i := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.WaferPreparationChoice
