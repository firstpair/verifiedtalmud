import VerifiedTalmud.Catalog

namespace Talmud.ClaimPublicity
open Catalog
set_option autoImplicit false

def objection (p : Person) (e k : Prop) := p=«rava» ∧ (e ∧ ¬k)

theorem privateSale (e k : Prop) (h : objection «rava» e k) : ¬objection «rava» False k ∧ ¬k := by
  unfold objection at *
  grind

theorem test (e k : Prop) (h : ¬objection «rava» e k) (x : e) : k ∧ objection «rava» e False := by
  unfold objection at *
  grind

end Talmud.ClaimPublicity
