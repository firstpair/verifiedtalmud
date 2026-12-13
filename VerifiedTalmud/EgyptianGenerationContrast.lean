import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 75a:2-4. Rabbi Yohanan identifies a second-generation Egyptian as the difference between the first reading and Rabbi Yose’s offspring test.
MODEL: The first name indexes Yohanan’s reconstruction of the initial reading, not his personal ruling. Compare disqualification by a prohibited union and by status of offspring.
-/
namespace Talmud.EgyptianGenerationContrast
open Catalog

def test (v : Person) (u p : Prop) := v=«rabbi-yochanan-b-napacha» ∧ u ∨ v=«rabbi-yose-b-chalafta» ∧ p

theorem criterion (u p : Prop) :
    test «rabbi-yochanan-b-napacha» u p ∧ ¬test «rabbi-yose-b-chalafta» u p ↔ u ∧ ¬p := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (u p : Prop) (q : p → u) :
    (test «rabbi-yochanan-b-napacha» u p ↔ test «rabbi-yose-b-chalafta» u p) ↔ (u → p) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.EgyptianGenerationContrast
