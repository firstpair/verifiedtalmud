import VerifiedTalmud.Catalog

namespace Talmud.HealthyPartaker
open Catalog
set_option autoImplicit false

def prepared (p : Person) (v h a : Prop) := p=«rav-pappa» ∧ (v ∧ h ∨ ¬v ∧ a)

theorem reversal (h a : Prop) : (prepared «rav-pappa» True h a ∧ ¬ prepared «rav-pappa» False h a) ↔ h ∧ ¬a := by
  unfold prepared at *
  grind

theorem usual (h a : Prop) : (¬ prepared «rav-pappa» True h a ∧ prepared «rav-pappa» False h a) ↔ ¬h ∧ a := by
  unfold prepared at *
  grind

end Talmud.HealthyPartaker
