import VerifiedTalmud.Catalog

namespace Talmud.DaylightSource
open Catalog
set_option autoImplicit false

def resources (p : Person) (e v l : Prop) := p=«rava» ∧ ((e → ¬v) ∧ (v ∨ l))

theorem separation (e v l : Prop) (x : resources «rava» e v l) (a : e) : ¬v ∧ l := by
  unfold resources at *
  grind

theorem alternative (e : Prop) : (resources «rava» e True False ∨ resources «rava» e True True) ↔ ¬e := by
  unfold resources at *
  grind

end Talmud.DaylightSource
