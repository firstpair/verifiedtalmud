import VerifiedTalmud.Catalog

namespace Talmud.CompassionPrecedent
open Catalog
set_option autoImplicit false

def precedent (p : Person) (r c l : Prop) := p=«rabbi-shimon-b-eliyakim» ∧ (r ∧ c ∧ ¬l)

theorem objection (r c l : Prop) (h : precedent «rabbi-shimon-b-eliyakim» r c l) : ¬(r → l) ∧ ¬(c → l) := by
  unfold precedent at *
  grind

theorem learner (r c l : Prop) (h : precedent «rabbi-shimon-b-eliyakim» r c l) (f : Prop) (k : r → f) : f ∧ ¬(f ↔ l) := by
  unfold precedent at *
  grind

end Talmud.CompassionPrecedent
