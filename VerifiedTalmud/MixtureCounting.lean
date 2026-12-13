import VerifiedTalmud.Catalog

namespace Talmud.MixtureCounting
open Catalog
set_option autoImplicit false

def sufficient (p : Person) (q a : Nat) (i : Prop) := p=«rav-nachman-b-yaakov» ∧ (60*q≤a ∨ i ∧ 60*q≤a+q)

theorem band (q a : Nat) : (sufficient «rav-nachman-b-yaakov» q a True ∧ ¬ sufficient «rav-nachman-b-yaakov» q a False) ↔ 59*q≤a ∧ a<60*q := by
  unfold sufficient at *
  grind

theorem common (q a : Nat) (h : sufficient «rav-nachman-b-yaakov» q a False) : sufficient «rav-nachman-b-yaakov» q a True ∧ sufficient «rav-nachman-b-yaakov» q (a-q) True := by
  unfold sufficient at *
  grind

end Talmud.MixtureCounting
