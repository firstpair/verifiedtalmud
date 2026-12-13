import VerifiedTalmud.Catalog

namespace Talmud.PriestlyPortions
open Catalog
set_option autoImplicit false

def partition (p : Person) (v w e : Prop) := p=«rava» ∧ (w ↔ v) ∧ ¬e

theorem counter (v w e : Prop) (x : partition «rava» v w e) : (¬w ∧ ¬e ↔ ¬v) ∧ ¬partition «rava» v (¬w) e := by
  unfold partition at *
  grind

theorem reverse (v w e : Prop) (x : partition «rava» v w e) : partition «rava» (¬v) (¬w) e ∧ ¬partition «rava» (¬v) w e := by
  unfold partition at *
  grind

end Talmud.PriestlyPortions
