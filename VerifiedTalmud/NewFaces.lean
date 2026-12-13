import VerifiedTalmud.Catalog

namespace Talmud.NewFaces
open Catalog
set_option autoImplicit false

def retained (p : Person) (d : Nat) (newFaces : Bool) :=
  if p = «rabbi-eliezer-b-hyrcanus» then 2 ≤ d ∧ newFaces = false
  else 3 ≤ d

theorem exactly (d : Nat) (h : d ≤ 7) (f : Bool) :
    ¬(retained «rabbi-eliezer-b-hyrcanus» d f ↔ retained «rabbi-yehoshua-b-hananyah» d f) ↔
      (d = 2 ∧ f = false) ∨ (3 ≤ d ∧ d ≤ 7 ∧ f = true) := by
  cases f <;> simp [retained,show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» by decide] <;> omega

theorem combined (d : Nat) (h : 3 ≤ d ∧ d ≤ 7) (f : Bool) :
    retained «rabbi-yehoshua-b-hananyah» d f ∧
    (retained «rabbi-eliezer-b-hyrcanus» d f ↔ f = false) := by
  simp [retained,show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» by decide]
  omega

end Talmud.NewFaces
