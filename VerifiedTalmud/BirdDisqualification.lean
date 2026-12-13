import VerifiedTalmud.Catalog

namespace Talmud.BirdDisqualification
open Catalog
set_option autoImplicit false

def contact (p : Person) (d t : Prop) := p=«abba-shaul» ∧ d ∧ t

theorem disagree (d t : Prop) (h : contact «abba-shaul» d t) : ¬(d ∧ ¬t) ∧ ¬(d → ¬t) := by
  unfold contact at *
  grind

theorem test (d t : Prop) (x : d) : (¬contact «abba-shaul» d t ↔ ¬t) ∧ (t → ¬(d ∧ ¬t)) := by
  unfold contact at *
  grind

end Talmud.BirdDisqualification
