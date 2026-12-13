import VerifiedTalmud.Catalog

namespace Talmud.AggadicLearning
open Catalog
set_option autoImplicit false

def contrast (p : Person) (k d r : Prop) := p=«rabbi-levi» ∧ (k ∧ ¬d ∧ ¬r)

theorem authority (k d r : Prop) (x : contrast «rabbi-levi» k d r) : ¬(k → d ∨ r) := by
  unfold contrast at *
  grind

theorem necessary (k d r : Prop) (x : contrast «rabbi-levi» k d r) (t : Prop) (y : t → d ∨ r) : ¬t ∧ ¬(k → t) := by
  unfold contrast at *
  grind

end Talmud.AggadicLearning
