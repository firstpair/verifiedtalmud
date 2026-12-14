import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 94a:10-12. Rabbi Eliezer’s path precedent is challenged using Rav’s restriction to a lost route.
MODEL: Distinguish the proposed unrestricted reading of the precedent from Rav’s qualification. Count only this ground for recognizing a selected way, without deciding the courtyard case.
-/
namespace Talmud.LostPathAnalogy
open Catalog

def test (v : Person) (s l : Prop) := s ∧ (v=«rabbi-eliezer-b-hyrcanus» ∨ v=«rav» ∧ l)

theorem criterion (s l : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» s l ↔ test «rav» s l) ↔ (s → l) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rav»] at * <;> grind

theorem boundary (s l : Prop) (h : test «rabbi-eliezer-b-hyrcanus» s l) :
    (test «rav» s l ↔ ¬test «rav» s (¬l)) ∧ ¬(test «rav» s l ∧ test «rav» s (¬l)) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rav»] at * <;> grind

end Talmud.LostPathAnalogy
