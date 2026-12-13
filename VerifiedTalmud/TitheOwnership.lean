import VerifiedTalmud.Catalog

namespace Talmud.TitheOwnership
open Catalog
set_option autoImplicit false

def rights (p : Person) (r f e : Prop) := p=«rabbi-meir» ∧ ((f → r) ∧ ¬e)

theorem independence (r f e : Prop) (x : rights «rabbi-meir» r f e) (h : f) : ¬(r → e) ∧ ¬rights «rabbi-meir» e f r := by
  unfold rights at *
  grind

theorem qualification (r e : Prop) : (rights «rabbi-meir» r True e ∧ rights «rabbi-meir» r False e) ↔ r ∧ ¬e := by
  unfold rights at *
  grind

end Talmud.TitheOwnership
