import VerifiedTalmud.Catalog

namespace Talmud.PreoccupiedDuty
open Catalog
set_option autoImplicit false

def pending (p : Person) (d u : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ (u<d)

theorem last (d u : Nat) (x : pending «rabbi-yehoshua-b-hananyah» d u) : ¬pending «rabbi-yehoshua-b-hananyah» d (u+1) ↔ d=u+1 := by
  unfold pending at *
  grind

theorem error (d u k : Nat) (x : pending «rabbi-yehoshua-b-hananyah» d u) : pending «rabbi-yehoshua-b-hananyah» d (u+k) ↔ k<d-u := by
  unfold pending at *
  grind

end Talmud.PreoccupiedDuty
