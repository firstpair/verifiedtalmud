import VerifiedTalmud.Catalog

namespace Talmud.FestivalDivision
open Catalog
set_option autoImplicit false

def division (p : Person) (study food : Nat) :=
  (p = «rabbi-eliezer-b-hyrcanus» ∧ (study = 0 ∨ food = 0)) ∨
  (p = «rabbi-yehoshua-b-hananyah» ∧ study = food)

theorem overlap (a b : Nat) :
    (division «rabbi-eliezer-b-hyrcanus» a b ∧ division «rabbi-yehoshua-b-hananyah» a b)
    ↔ a+b = 0 := by
  have h : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  simp [division,h,Ne.symm h]
  omega

theorem feasible (total : Nat) :
    (∃ a b, division «rabbi-yehoshua-b-hananyah» a b ∧ a+b = total) ↔ total%2 = 0 := by
  have h : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  simp [division,h]
  constructor
  · rintro ⟨a,ha⟩
    omega
  · intro h
    exact ⟨total/2,by omega⟩

end Talmud.FestivalDivision
