import VerifiedTalmud.Catalog

namespace Talmud.LackingTutor
open Catalog
set_option autoImplicit false

def qualified (p : Person) (e k t : Prop) := p=«rava» ∧ (e ∧ k ∧ ¬t)

theorem limited (e k t : Prop) (h : e) : ¬qualified «rava» e k t ↔ ¬k ∨ t := by
  unfold qualified at *
  grind

theorem change (e k t u : Prop) (h : qualified «rava» e k t) (i : ¬qualified «rava» e k u) : ¬t ∧ u := by
  unfold qualified at *
  grind

end Talmud.LackingTutor
