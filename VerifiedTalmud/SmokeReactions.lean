import VerifiedTalmud.Catalog

namespace Talmud.SmokeReactions
open Catalog
set_option autoImplicit false

def sign (person : Person) (d : Nat) (p h : Prop) := person=«rav-yitzhak-b-avudimi» ∧ (d=0 ∧ p ∧ ¬h ∨ d=1 ∧ ¬p ∧ h ∨ d=2 ∧ p ∧ h ∨ d=3 ∧ ¬p ∧ ¬h)

theorem recover (d e : Nat) (p h u v : Prop) (x : sign «rav-yitzhak-b-avudimi» d p h) (y : sign «rav-yitzhak-b-avudimi» e u v) : (d=e ↔ (p ↔ u) ∧ (h ↔ v)) := by
  unfold sign at *
  grind

theorem axis (d : Nat) (p h : Prop) (x : sign «rav-yitzhak-b-avudimi» d p h) : ((p ↔ h) ↔ d≥2) ∧ ((p ↔ ¬h) ↔ d<2) := by
  unfold sign at *
  grind

end Talmud.SmokeReactions
