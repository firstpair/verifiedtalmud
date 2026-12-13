import VerifiedTalmud.Catalog

namespace Talmud.FractionalFreedom
open Catalog
set_option autoImplicit false

def scope (p : Person) (o s r : Prop) := p=«rabbi-abun-jerusalem» ∧ ((r ↔ s ∨ ¬o))

theorem divide (o s : Prop) : ¬scope «rabbi-abun-jerusalem» o s True ↔ o ∧ ¬s := by
  unfold scope at *
  grind

theorem partnership (s r : Prop) (x : scope «rabbi-abun-jerusalem» True s r) (y : ¬r) : scope «rabbi-abun-jerusalem» False s True ∧ ¬s := by
  unfold scope at *
  grind

end Talmud.FractionalFreedom
