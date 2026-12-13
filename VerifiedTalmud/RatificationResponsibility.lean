import VerifiedTalmud.Catalog

namespace Talmud.RatificationResponsibility
open Catalog
set_option autoImplicit false

def produce (p : Person) (r h k : Prop) := p=«rabbi-meir» ∧ ((r → h) ∧ (h → k))

theorem chain (r h k : Prop) (x : produce «rabbi-meir» r h k) (y : r) : h ∧ k := by
  unfold produce at *
  grind

theorem reverse : produce «rabbi-meir» False False True ∧ produce «rabbi-meir» True True True := by
  unfold produce at *
  grind

end Talmud.RatificationResponsibility
