import VerifiedTalmud.Catalog

namespace Talmud.PupilResponsibility
open Catalog
set_option autoImplicit false

def account (p : Person) (s t r : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ (s+t=10 ∧ r=s+t)

theorem omission (s t r : Nat) (h : account «rabbi-yehoshua-b-hananyah» s t r) : r>t ↔ 0<s := by
  unfold account at *
  grind

theorem exchange (s t r : Nat) (h : account «rabbi-yehoshua-b-hananyah» s t r) (x : 0<t) : account «rabbi-yehoshua-b-hananyah» (s+1) (t-1) r ∧ s+1≤r := by
  unfold account at *
  grind

end Talmud.PupilResponsibility
