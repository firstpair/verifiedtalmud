import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 58a:11-12. Rabbi Eliezer and Rabbi Yehoshua differ over offspring in the proposed conception-before-injury case.
MODEL: Use the passage’s hierarchy in which altar eligibility entails ordinary eligibility. Encode only their altar positions, leaving ordinary status otherwise open.
-/
namespace Talmud.OffspringLeniencyScope
open Catalog

def test (v : Person) (a o : Prop) := (a → o) ∧ (v=«rabbi-eliezer-b-hyrcanus» ∧ ¬a ∨ v=«rabbi-yehoshua-b-hananyah» ∧ a)

theorem criterion (a o : Prop) (h : test «rabbi-yehoshua-b-hananyah» a o) :
    o ∧ ¬test «rabbi-eliezer-b-hyrcanus» a o := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (a : Prop) :
    test «rabbi-eliezer-b-hyrcanus» a False ∧ test «rabbi-eliezer-b-hyrcanus» a True ↔ ¬a := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.OffspringLeniencyScope
