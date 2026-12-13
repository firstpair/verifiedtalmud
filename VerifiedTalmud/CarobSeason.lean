import VerifiedTalmud.Catalog

namespace Talmud.CarobSeason
open Catalog
set_option autoImplicit false

def past (p : Person) (e t : Prop) := p=«rabbi-nehemiyah» ∧ (e ∧ t)

theorem split (e t : Prop) : (e ∧ ¬past «rabbi-nehemiyah» e t) ↔ e ∧ ¬t := by
  unfold past at *
  grind

theorem compare (e f : Prop) : (past «rabbi-nehemiyah» e True ↔ past «rabbi-nehemiyah» f False) ↔ ¬e := by
  unfold past at *
  grind

end Talmud.CarobSeason
