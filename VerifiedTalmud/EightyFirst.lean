import VerifiedTalmud.Catalog

namespace Talmud.EightyFirst
open Catalog
set_option autoImplicit false

def gap (e t b : Nat) := (e≤t ∧ t<b)

theorem delay (e t b : Nat) (x : gap e t b) : e<b ∧ t-e<b-e := by
  unfold gap at *
  grind

theorem partition (e t b : Nat) : ¬ gap e t b ↔ t<e ∨ b≤t := by
  unfold gap at *
  grind

end Talmud.EightyFirst
