import VerifiedTalmud.Catalog

namespace Talmud.FlavorEvidence
open Catalog
set_option autoImplicit false

def test (p : Person) (c t g : Prop) := p=«rava» ∧ (c ∧ t ∨ g)

theorem access (c t g : Prop) : test «rava» c t g ∧ ¬test «rava» c t False ↔ g ∧ ¬(c ∧ t) := by
  unfold test at *
  grind

theorem difference (c g : Prop) : test «rava» c True g ∧ ¬test «rava» c False g ↔ c ∧ ¬g := by
  unfold test at *
  grind

end Talmud.FlavorEvidence
