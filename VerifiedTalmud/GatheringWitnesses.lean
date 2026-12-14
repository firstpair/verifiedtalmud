import VerifiedTalmud.Catalog

namespace Talmud.GatheringWitnesses
open Catalog
set_option autoImplicit false

def support (p : Person) (v a b h : Prop) := p=«rav-nachman-b-yaakov» ∧ (h ↔ v ∨ a ∨ b)

theorem remove (v a b h : Prop) (x : support «rav-nachman-b-yaakov» v a b h) : (h ∧ ¬(support «rav-nachman-b-yaakov» False a b h) ↔ v ∧ ¬a ∧ ¬b) := by
  unfold support at *
  grind

theorem sources (a b : Prop) (x : support «rav-nachman-b-yaakov» False a b True) : support «rav-nachman-b-yaakov» True a b True ∧ ¬(support «rav-nachman-b-yaakov» False a b False) := by
  unfold support at *
  grind

end Talmud.GatheringWitnesses
