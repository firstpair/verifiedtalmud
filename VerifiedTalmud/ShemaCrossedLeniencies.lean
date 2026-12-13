import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 2:4:1-2. Yose requires audibility but excuses inexact letters. Rav adopts the lenient side in both disputes.
MODEL: Restrict to proper order and at most one defect. Do not combine leniencies in the double failure.
-/
namespace Talmud.ShemaCrossedLeniencies
open Catalog

def test (v : Person) (heard precise : Prop) := (heard ∨ precise) ∧ (v=«rabbi-yose-b-chalafta» ∧ heard ∨ v=«rav»)

theorem criterion (h p : Prop) :
    test «rav» h p ∧ ¬test «rabbi-yose-b-chalafta» h p ↔ ¬h ∧ p := by
  simp [test,«rabbi-yose-b-chalafta»,«rav»] at * <;> grind

theorem boundary (h p : Prop) :
    test «rav» h p ∧ test «rav» p h ∧ ¬(test «rabbi-yose-b-chalafta» h p ∧ test «rabbi-yose-b-chalafta» p h) ↔ ¬(h ↔ p) := by
  simp [test,«rabbi-yose-b-chalafta»,«rav»] at * <;> grind

end Talmud.ShemaCrossedLeniencies
