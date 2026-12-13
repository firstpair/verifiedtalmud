import VerifiedTalmud.Catalog

namespace Talmud.ConcealedClaim
open Catalog
set_option autoImplicit false

def exception (p : Person) (h t : Prop) := p=«abaye» ∧ h ∧ t

theorem limit (h t : Prop) : h ∧ ¬exception «abaye» h t ↔ h ∧ ¬t := by
  unfold exception at *
  grind

theorem common (h t : Prop) (h1 : exception «abaye» h t) : t ∧ ¬exception «abaye» False t ∧ ¬exception «abaye» h False := by
  unfold exception at *
  grind

end Talmud.ConcealedClaim
