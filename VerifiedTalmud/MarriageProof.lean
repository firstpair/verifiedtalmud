import VerifiedTalmud.Catalog

namespace Talmud.MarriageProof
open Catalog
set_option autoImplicit false

def effects (p : Person) (k d r : Prop) := p=«rebbi-crispus» ∧ (k ∧ d ∧ (d → ¬r))

theorem contrast (k d r : Prop) (x : effects «rebbi-crispus» k d r) : ¬(k → r) ∧ ¬(k → ¬d) := by
  unfold effects at *
  grind

theorem block (k r : Prop) : (effects «rebbi-crispus» k True r ∧ ¬effects «rebbi-crispus» k False r) ↔ k ∧ ¬r := by
  unfold effects at *
  grind

end Talmud.MarriageProof
