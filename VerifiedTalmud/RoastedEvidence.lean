import VerifiedTalmud.Catalog

namespace Talmud.RoastedEvidence
open Catalog
set_option autoImplicit false

def proofOf (p : Person) (ordinary kernels : Bool) :=
  ordinary || (p = «rabbi-yohanan-b-berokah» && kernels)

theorem robust (a b k : Bool) :
    (proofOf «rabbi-yohanan-b-berokah» a k && proofOf «rabbi-yohanan-b-berokah» b k) = true ↔ k = true ∨ (a = true ∧ b = true) := by
  cases a <;> cases b <;> cases k <;> decide

theorem decisive (a k : Bool) :
    proofOf «rabbi-yohanan-b-berokah» a k ≠ a ↔ a = false ∧ k = true := by
  cases a <;> cases k <;> decide

end Talmud.RoastedEvidence
