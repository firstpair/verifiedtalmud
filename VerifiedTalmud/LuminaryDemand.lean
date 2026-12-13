import VerifiedTalmud.Catalog

namespace Talmud.LuminaryDemand
open Catalog
set_option autoImplicit false

def demand (p : Person) (j e : Prop) := p=«rava» ∧ ((j ↔ e))

theorem withhold (j e : Prop) (x : demand «rava» j e) (h : ¬j) : ¬e ∧ ¬demand «rava» j True := by
  unfold demand at *
  grind

theorem override (j e : Prop) (h : demand «rava» j e) : ¬demand «rava» j (¬e) ∧ demand «rava» (¬j) (¬e) := by
  unfold demand at *
  grind

end Talmud.LuminaryDemand
