import VerifiedTalmud.Catalog

namespace Talmud.DedicationStage
open Catalog
set_option autoImplicit false

def status (p : Person) (o h : Prop) := p=«rava» ∧ (h ↔ o)

theorem transfer (o h k : Prop) (x : status «rava» o h) (y : status «rava» (¬o) k) : (h ↔ ¬k) ∧ (h ∨ k) := by
  unfold status at *
  grind

theorem thirdState (o h : Prop) (x : status «rava» o h) : ¬(¬o ∧ h) ∧ ¬(o ∧ ¬h) := by
  unfold status at *
  grind

end Talmud.DedicationStage
