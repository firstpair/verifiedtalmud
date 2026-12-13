import VerifiedTalmud.Catalog

namespace Talmud.LienCancellation
open Catalog
set_option autoImplicit false

def discharge (p : Person) (h c e : Prop) := p=«rava» ∧ (h ∨ c ∨ e)

theorem single (h c e : Prop) (x : discharge «rava» h c e) : ¬discharge «rava» False c e ↔ h ∧ ¬c ∧ ¬e := by
  unfold discharge at *
  grind

theorem residual (h c : Prop) : discharge «rava» h c False ∧ ¬discharge «rava» h False False ↔ c ∧ ¬h := by
  unfold discharge at *
  grind

end Talmud.LienCancellation
