import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 3:5:14. Hillel is named at Jericho and Samuel at Yavne. The elders look to Samuel and then Eliezer.
MODEL: Take the elders’ candidates as completing each pair for comparison, not as second names pronounced by the voice.
-/
namespace Talmud.JerichoYavnePairs
open Catalog

def test (v : Person) (yavne : Prop) := ¬yavne ∧ (v=«hillel» ∨ v=«shmuel-the-little») ∨ yavne ∧ (v=«shmuel-the-little» ∨ v=«rabbi-eliezer-b-hyrcanus»)

theorem criterion (x : Person) :
    test x False ∧ test x True ↔ x=«shmuel-the-little» ∧ x≠«hillel» ∧ x≠«rabbi-eliezer-b-hyrcanus» := by
  simp [test,«hillel»,«shmuel-the-little»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (x : Person) :
    test x False ∧ ¬test x True ↔ x=«hillel» ∧ x≠«rabbi-eliezer-b-hyrcanus» ∧ x≠«shmuel-the-little» := by
  simp [test,«hillel»,«shmuel-the-little»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.JerichoYavnePairs
