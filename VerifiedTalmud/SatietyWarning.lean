import VerifiedTalmud.Catalog

namespace Talmud.SatietyWarning
open Catalog
set_option autoImplicit false

def sequence (p : Person) (s h f : Prop) := p=«rav-sheshet» ∧ ((s → h) ∧ (h → f))

theorem warning (s h f : Prop) (x : sequence «rav-sheshet» s h f) : (s → f) ∧ (¬f → ¬s ∧ ¬h) := by
  unfold sequence at *
  grind

theorem weaker (s f : Prop) : (sequence «rav-sheshet» s True f ∨ sequence «rav-sheshet» s False f) ↔ (s → f) := by
  unfold sequence at *
  grind

end Talmud.SatietyWarning
