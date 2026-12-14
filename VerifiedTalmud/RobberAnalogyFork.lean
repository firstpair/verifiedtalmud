import VerifiedTalmud.Catalog

namespace Talmud.RobberAnalogyFork
open Catalog
set_option autoImplicit false

def parallel (p : Person) (r t : Prop) := p=«rabi» ∧ (t ↔ r)

theorem uncertain : parallel «rabi» True True ∧ parallel «rabi» False False := by
  unfold parallel at *
  grind

theorem detect (r t : Prop) (k : parallel «rabi» r t) : (¬t ↔ ¬r) ∧ ¬parallel «rabi» (¬r) t := by
  unfold parallel at *
  grind

end Talmud.RobberAnalogyFork
