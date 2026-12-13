import VerifiedTalmud.Catalog

namespace Talmud.IndependentBlemishes
open Catalog
set_option autoImplicit false

def barrier (p : Person) (h s b : Prop) := p=«rava» ∧ ((h ∧ s) ∨ (h ∧ b) ∨ (s ∧ b))

theorem isolate (h s b : Prop) : barrier «rava» h s b ∧ ¬barrier «rava» False s b ↔ h ∧ (s ↔ ¬b) := by
  unfold barrier at *
  grind

theorem allPairs (h s b : Prop) : barrier «rava» h s False ∧ barrier «rava» h False b ∧ barrier «rava» False s b ↔ h ∧ s ∧ b := by
  unfold barrier at *
  grind

end Talmud.IndependentBlemishes
