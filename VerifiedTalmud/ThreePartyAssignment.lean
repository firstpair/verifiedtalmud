import VerifiedTalmud.Catalog

namespace Talmud.ThreePartyAssignment
open Catalog
set_option autoImplicit false

def acquires (p : Person) (t l d : Prop) := p=«rav» ∧ t ∧ (¬l ∨ d)

theorem divergence (t l : Prop) : acquires «rav» t l True ∧ ¬acquires «rav» t l False ↔ t ∧ l := by
  unfold acquires at *
  grind

theorem common (t l : Prop) : acquires «rav» t l True ∧ acquires «rav» t l False ↔ t ∧ ¬l := by
  unfold acquires at *
  grind

end Talmud.ThreePartyAssignment
