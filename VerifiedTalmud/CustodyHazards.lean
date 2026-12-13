import VerifiedTalmud.Catalog

namespace Talmud.CustodyHazards
open Catalog
set_option autoImplicit false

def exposed (h w m t : Prop) := ((h ∧ m) ∨ (w ∧ t))

theorem safe (h w : Prop) : (¬ exposed h w True False ∧ ¬ exposed h w False True) ↔ ¬h ∧ ¬w := by
  unfold exposed at *
  grind

theorem tradeoff (m t : Prop) : (¬ exposed False True m t ∧ exposed True False m t) ↔ m ∧ ¬t := by
  unfold exposed at *
  grind

end Talmud.CustodyHazards
