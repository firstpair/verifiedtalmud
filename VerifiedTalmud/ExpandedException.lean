import VerifiedTalmud.Catalog

namespace Talmud.ExpandedException
open Catalog
set_option autoImplicit false

def inclusion (p : Person) (e s i : Prop) := p=«rabbi-akiva» ∧ ((e → s) ∧ (s → i))

theorem require (e s i : Prop) (x : inclusion «rabbi-akiva» e s i) (q : ¬i) : ¬s ∧ ¬e := by
  unfold inclusion at *
  grind

theorem scope (e i : Prop) : (inclusion «rabbi-akiva» e True i ∨ inclusion «rabbi-akiva» e False i) ↔ (e → i) := by
  unfold inclusion at *
  grind

end Talmud.ExpandedException
