import VerifiedTalmud.Catalog

namespace Talmud.TitheObjection
open Catalog
set_option autoImplicit false

def allRabbinic (p : Person) (e m t : Prop) := p=«abaye» ∧ (e ∧ m ∧ t)

theorem objection (e m : Prop) (x : allRabbinic «abaye» e m False) : False := by
  unfold allRabbinic at *
  grind

theorem needed (e m t : Prop) (x : e) (y : m) : ¬ allRabbinic «abaye» e m t ↔ ¬t := by
  unfold allRabbinic at *
  grind

end Talmud.TitheObjection
