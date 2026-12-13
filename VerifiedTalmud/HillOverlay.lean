import VerifiedTalmud.Catalog

namespace Talmud.HillOverlay
open Catalog
set_option autoImplicit false

def reading (p : Person) (m h a : Prop) := p=«rabbi-yose-hagelili» ∧ (¬m ∧ h ∧ a)

theorem distinction (m h : Prop) (x : reading «rabbi-yose-hagelili» m h m) : False := by
  unfold reading at *
  grind

theorem overlay (m h a : Prop) (x : reading «rabbi-yose-hagelili» m h a) : (h ↔ a) ∧ ¬(h → m) := by
  unfold reading at *
  grind

end Talmud.HillOverlay
