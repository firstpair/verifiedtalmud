import VerifiedTalmud.Catalog

namespace Talmud.MinorReturnFence
open Catalog
set_option autoImplicit false

def decree (p : Person) (o g : Prop) := p=«rav-ashi» ∧ (o ∨ g)

theorem outside (o g : Prop) : (decree «rav-ashi» o g ∧ ¬o) ↔ g ∧ ¬o := by
  unfold decree at *
  grind

theorem diagnosis (o g h : Prop) : ((decree «rav-ashi» o g ↔ decree «rav-ashi» o h) ↔ o ∨ (g ↔ h)) := by
  unfold decree at *
  grind

end Talmud.MinorReturnFence
