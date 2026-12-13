import VerifiedTalmud.Catalog

namespace Talmud.GraveException
open Catalog
set_option autoImplicit false

def bar (p : Person) (f v : Prop) := p=«rav-zera» ∧ (f ∧ v)

theorem grave (f v : Prop) (h : f) (k : ¬bar «rav-zera» f v) : ¬v ∧ ¬(f → bar «rav-zera» f v) := by
  unfold bar at *
  grind

theorem separate (f g v w : Prop) (h : bar «rav-zera» f v) (k : ¬bar «rav-zera» g w) (j : g) : v ∧ ¬w := by
  unfold bar at *
  grind

end Talmud.GraveException
