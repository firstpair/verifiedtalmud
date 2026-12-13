import VerifiedTalmud.Catalog

namespace Talmud.RegionalLineage
open Catalog
set_option autoImplicit false

def lands (p : Person) (b m : Prop) := p=«shmuel-(amora)» ∧ (b ∨ ¬m)

theorem difference (b : Prop) : (lands «shmuel-(amora)» b False ∧ ¬lands «shmuel-(amora)» b True) ↔ ¬b := by
  unfold lands at *
  grind

theorem uniform (m : Prop) : (lands «shmuel-(amora)» True m ↔ lands «shmuel-(amora)» False m) ↔ ¬m := by
  unfold lands at *
  grind

end Talmud.RegionalLineage
