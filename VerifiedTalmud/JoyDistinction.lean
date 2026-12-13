import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 39b:4-6. Yose bar Hanina distinguishes personal rejoicing from causing others to rejoice.
MODEL: Compare a personal reading of the verse with a causative reading in the presence of the stated denial of personal joy.
-/
namespace Talmud.JoyDistinction
open Catalog

def test (v : Person) (personal causes reading : Prop) := v=«rabbi-yose-b-chanina» ∧ ¬personal ∧ ((reading ∧ causes) ∨ (¬reading ∧ personal))

theorem criterion (p c : Prop) :
    (∃ r : Prop, test «rabbi-yose-b-chanina» p c r) ↔ ¬p ∧ c := by
  constructor
  · rintro ⟨r,h⟩
    simp [test] at * <;> grind
  · intro h
    exact ⟨True,by simp [test] at * <;> grind⟩

theorem boundary (p c r : Prop) (h : test «rabbi-yose-b-chanina» p c r) :
    r ∧ ¬(p ↔ c) := by
  simp [test] at * <;> grind

end Talmud.JoyDistinction
