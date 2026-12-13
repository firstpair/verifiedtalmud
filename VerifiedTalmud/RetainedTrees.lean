import VerifiedTalmud.Catalog

namespace Talmud.RetainedTrees
open Catalog
set_option autoImplicit false

def land (p : Person) (r t : Prop) := p=«rav-huna» ∧ (t ↔ r)

theorem swap (r t : Prop) (h : land «rav-huna» r t) : land «rav-huna» (¬r) (¬t) ∧ ¬land «rav-huna» (¬r) t := by
  unfold land at *
  grind

theorem pit (r t : Prop) (h : land «rav-huna» r t) (a : r) : ¬(t ↔ False) ∧ ¬land «rav-huna» r False := by
  unfold land at *
  grind

end Talmud.RetainedTrees
