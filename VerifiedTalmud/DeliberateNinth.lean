import VerifiedTalmud.Catalog

namespace Talmud.DeliberateNinth
open Catalog
set_option autoImplicit false

def ninth (p : Person) (e k : Prop) := p=«rabbi-yudan» ∧ ((e → k) ∧ (¬e → ¬k))

theorem dispute (e k : Prop) (x : ninth «rabbi-yudan» e k) : (¬k ↔ ¬e) ∧ (k ↔ e) := by
  unfold ninth at *
  grind

theorem evidence (e : Prop) (x : e) : ninth «rabbi-yudan» e True ∧ ¬ninth «rabbi-yudan» e False := by
  unfold ninth at *
  grind

end Talmud.DeliberateNinth
