import VerifiedTalmud.Catalog

namespace Talmud.DecreeSubstitution
open Catalog
set_option autoImplicit false

def drawn (p : Person) (m d s : Prop) := p=«rav-mesharshiya» ∧ m ∧ (¬d ∨ s)

theorem divide (m d : Prop) : drawn «rav-mesharshiya» m d True ∧ ¬drawn «rav-mesharshiya» m d False ↔ m ∧ d := by
  unfold drawn at *
  grind

theorem agreement (m d : Prop) : (drawn «rav-mesharshiya» m d True ↔ drawn «rav-mesharshiya» m d False) ↔ (d → ¬m) := by
  unfold drawn at *
  grind

end Talmud.DecreeSubstitution
