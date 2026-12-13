import VerifiedTalmud.Catalog

namespace Talmud.DoorDecree
open Catalog
set_option autoImplicit false

def allow (p : Person) (b r f : Prop) := p=«rava» ∧ ¬b ∧ ¬(r ∧ f)

theorem split (b f : Prop) : allow «rava» b False f ∧ ¬allow «rava» b True f ↔ ¬b ∧ f := by
  unfold allow at *
  grind

theorem symmetric (b f : Prop) : (allow «rava» b False f ↔ allow «rava» b True f) ↔ b ∨ ¬f := by
  unfold allow at *
  grind

end Talmud.DoorDecree
