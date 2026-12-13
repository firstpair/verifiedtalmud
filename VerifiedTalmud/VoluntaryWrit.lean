import VerifiedTalmud.Catalog

namespace Talmud.VoluntaryWrit
open Catalog
set_option autoImplicit false

def request (p : Person) (v g k : Prop) := p=«rav» ∧ ((v → g) ∧ (v → k))

theorem exclusion (v g k : Prop) (x : request «rav» v g k) : (¬g ∨ ¬k → ¬v) ∧ (g ∧ ¬k → ¬v) := by
  unfold request at *
  grind

theorem converse (k : Prop) : request «rav» False True k ∧ (request «rav» True True k ↔ k) := by
  unfold request at *
  grind

end Talmud.VoluntaryWrit
