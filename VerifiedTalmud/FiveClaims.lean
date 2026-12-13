import VerifiedTalmud.Catalog

namespace Talmud.FiveClaims
open Catalog
set_option autoImplicit false

def cautious (p : Person) (m t : Prop) := p=«rabbi-akiva» ∧ (¬m ∧ ¬t)

theorem neither (m t : Prop) : (¬(m ∧ t) ∧ ¬ cautious «rabbi-akiva» m t) ↔ ¬(m ↔ t) := by
  unfold cautious at *
  grind

theorem repair (m t : Prop) : (¬ cautious «rabbi-akiva» m t ∧ cautious «rabbi-akiva» False t) ↔ m ∧ ¬t := by
  unfold cautious at *
  grind

end Talmud.FiveClaims
