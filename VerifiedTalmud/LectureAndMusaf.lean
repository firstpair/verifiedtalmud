import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 28b:1-2. Rav Avya cites Rav Huna on eating before Musaf and Yoḥanan on anticipating communal prayer. The Gemara qualifies and rejects applications.
MODEL: Reconstruct the attempted scheduling argument where both restrictions are assumed, not a final legal conclusion. Eating must precede attendance.
-/
namespace Talmud.LectureAndMusaf
open Catalog

def test (v : Person) (community own meal : Nat) := (v=«rav-huna» ∧ own<meal) ∨ (v=«rabbi-yochanan-b-napacha» ∧ community≤own)

theorem criterion (c o m l : Nat) (h : test «rav-huna» c o m) (k : test «rabbi-yochanan-b-napacha» c o m) (x : m<l) :
    c+2≤l := by
  simp [test,«rav-huna»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (c l : Nat) :
    (∃ o m, test «rav-huna» c o m ∧ test «rabbi-yochanan-b-napacha» c o m ∧ m<l) ↔ c+2≤l := by
  constructor
  · rintro ⟨o,m,h,k,x⟩
    exact criterion c o m l h k x
  · intro h
    exact ⟨c,c+1,by simp [test,«rav-huna»,«rabbi-yochanan-b-napacha»] <;> omega⟩

end Talmud.LectureAndMusaf
