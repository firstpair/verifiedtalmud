import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 17a:2-3. Rav Yosef reads Rabbi Akiva’s change upon entry as continuing through exile.
MODEL: Compare the pre-entry permission to the proposed restoration. Time is measured on one ordered scale.
-/
namespace Talmud.EntryAndExile
open Catalog

def test (v : Person) (entry exile t : Nat) := entry<exile ∧ ((v=«rabbi-akiva» ∧ t<entry) ∨ (v=«rav-yosef-b-chiyya» ∧ exile≤t ∧ ¬(t<entry)))

theorem criterion (e x t : Nat) (h : e<x) :
    (¬test «rabbi-akiva» e x t ∧ ¬test «rav-yosef-b-chiyya» e x t) ↔ e≤t ∧ t<x := by
  simp [test,«rabbi-akiva»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (e x t k : Nat) (h : test «rav-yosef-b-chiyya» e x t) :
    test «rav-yosef-b-chiyya» e x (t+k) ∧ ¬test «rabbi-akiva» e x (t+k) := by
  simp [test,«rabbi-akiva»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.EntryAndExile
