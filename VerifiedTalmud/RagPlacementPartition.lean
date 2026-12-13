import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 29b:1. Rabbi Akiva splits the intermediate rag placements between Rabbi Eliezer and Rabbi Yehoshua.
MODEL: Fix an undiscarded cloth in one of the three sites. Use box, otherwise hook if marked, otherwise behind the door. Track retained significance for susceptibility.
-/
namespace Talmud.RagPlacementPartition
open Catalog

def test (v : Person) (b h : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∨ b ∨ v=«rabbi-akiva» ∧ h

theorem criterion (b h : Prop) :
    test «rabbi-eliezer-b-hyrcanus» b h ∧ ¬test «rabbi-yehoshua-b-hananyah» b h ∧ test «rabbi-akiva» b h ↔ ¬b ∧ h := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»,«rabbi-akiva»] at * <;> grind

theorem boundary (b h : Prop) :
    (test «rabbi-akiva» b h ↔ test «rabbi-yehoshua-b-hananyah» b h) ∧ test «rabbi-eliezer-b-hyrcanus» b h ↔ b ∨ ¬h := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»,«rabbi-akiva»] at * <;> grind

end Talmud.RagPlacementPartition
