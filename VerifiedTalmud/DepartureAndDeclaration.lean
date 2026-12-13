import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 52a:10-13. Rabbah and Rav Yosef disagree on what is common ground in the two-house case.
MODEL: Compare strict and lenient reconstructions of each account with fixed intention. Speech and departure are independent. No final assignment to an individual tanna is assumed.
-/
namespace Talmud.DepartureAndDeclaration
open Catalog

def test (v : Person) (t s d : Prop) := (v=«rabbah-b-nachmani» ∧ s ∧ (t → d)) ∨ (v=«rav-yosef-b-chiyya» ∧ d ∧ (t → s))

theorem criterion (s d : Prop) :
    test «rabbah-b-nachmani» True s d ↔ test «rabbah-b-nachmani» False s d ∧ test «rav-yosef-b-chiyya» False s d := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (t s d : Prop) :
    (test «rabbah-b-nachmani» t s d ↔ test «rav-yosef-b-chiyya» t s d) ↔ t ∨ (s ↔ d) := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.DepartureAndDeclaration
