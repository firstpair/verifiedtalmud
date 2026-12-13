import VerifiedTalmud.Catalog

namespace Talmud.MasterForger
open Catalog
set_option autoImplicit false

def reading (p : Person) (f m b : Prop) := p=«rav-ashi» ∧ ((f ∧ b) ∨ (¬f ∧ (b ∨ m)))

theorem backfire (m b : Prop) : (reading «rav-ashi» False m b ∧ ¬ reading «rav-ashi» True m b) ↔ m ∧ ¬b := by
  unfold reading at *
  grind

theorem common (m b : Prop) : (reading «rav-ashi» True m b ∧ reading «rav-ashi» False m b) ↔ b := by
  unfold reading at *
  grind

end Talmud.MasterForger
