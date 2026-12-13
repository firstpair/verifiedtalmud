import VerifiedTalmud.Catalog

namespace Talmud.TownTeachers
open Catalog
set_option autoImplicit false

def starts (reformer : Person) (district localAge : Nat) :=
  reformer = «yehoshua-b-gamla» ∧ (district = 16 ∨ district = 17) ∧
  (localAge = 6 ∨ localAge = 7)

theorem advance (d l : Nat) (h : starts «yehoshua-b-gamla» d l) :
    9 ≤ d-l ∧ d-l ≤ 11 ∧ (d-l = 10 ↔ (d = 16 ↔ l = 6)) := by
  unfold starts at h
  omega

theorem range (gap : Nat) :
    (∃ d l, starts «yehoshua-b-gamla» d l ∧ d-l = gap) ↔ 9 ≤ gap ∧ gap ≤ 11 := by
  constructor
  · rintro ⟨d,l,h,rfl⟩
    exact ⟨(advance _ _ h).1,(advance _ _ h).2.1⟩
  · intro h
    by_cases g : gap = 9
    · exact ⟨16,7,⟨rfl,.inl rfl,.inr rfl⟩,by omega⟩
    · exact ⟨gap+6,6,⟨rfl,by omega,.inl rfl⟩,by omega⟩

def route (ruler : Person) (town river broadBridge : Prop) :=
  ruler = «rava» ∧ town ∧ (river → broadBridge)

theorem bridge (town river : Prop) :
    route «rava» town river True ∧ ¬route «rava» town river False ↔ town ∧ river := by
  unfold route
  grind

end Talmud.TownTeachers
