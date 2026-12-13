import VerifiedTalmud.Catalog

namespace Talmud.JointPurification
open Catalog
set_option autoImplicit false

def allocation (i e f : Prop) := ((e ↔ ¬i) ∧ (f ↔ i))

theorem partition (i e f : Prop) (x : allocation i e f) : (e ∨ f) ∧ ¬(e ∧ f) := by
  unfold allocation at *
  grind

theorem swap (i e f : Prop) (x : allocation i e f) : allocation (¬i) f e ∧ ¬allocation (¬i) e f := by
  unfold allocation at *
  grind

end Talmud.JointPurification
