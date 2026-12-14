import VerifiedTalmud.Catalog

namespace Talmud.PossibleFalseReading
open Catalog
set_option autoImplicit false

def objection (p : Person) (v f t r : Prop) := p=«rav-ashi» ∧ ((f → ¬r) ∧ (t → ¬r) ∧ v)

theorem verses (v f t r : Prop) (h : objection «rav-ashi» v f t r) (k : f ∨ t) : v ∧ ¬r ∧ ¬(v → r) := by
  unfold objection at *
  grind

theorem residual (v f t r : Prop) (h : objection «rav-ashi» v f t r) (k : r) : ¬f ∧ ¬t := by
  unfold objection at *
  grind

end Talmud.PossibleFalseReading
