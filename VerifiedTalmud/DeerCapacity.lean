import VerifiedTalmud.Catalog

namespace Talmud.DeerCapacity
open Catalog
set_option autoImplicit false

def illness (p : Person) (f e l : Prop) := p=«rav-sheshet» ∧ ((f ↔ ¬e) ∧ (l ↔ f))

theorem division (f e l : Prop) (x : illness «rav-sheshet» f e l) : (e ↔ ¬l) ∧ ¬illness «rav-sheshet» f e (¬l) := by
  unfold illness at *
  grind

theorem coexist (l : Prop) : illness «rav-sheshet» l (¬l) l ∧ illness «rav-sheshet» (¬l) l (¬l) := by
  unfold illness at *
  grind

end Talmud.DeerCapacity
