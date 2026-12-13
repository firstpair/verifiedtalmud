import VerifiedTalmud.Catalog

namespace Talmud.OpenGroundSprinkle
open Catalog
set_option autoImplicit false

def contrast (p : Person) (s f l h : Prop) := p=«shimon-bar-yochai» ∧ (s ∧ ¬f ∧ (f ↔ l ∧ ¬h))

theorem prevention (s f l h : Prop) (x : contrast «shimon-bar-yochai» s f l h) (a : l) : h ∧ s ∧ ¬f := by
  unfold contrast at *
  grind

theorem alternative (l h : Prop) : contrast «shimon-bar-yochai» True False l h ↔ ¬l ∨ h := by
  unfold contrast at *
  grind

end Talmud.OpenGroundSprinkle
