import VerifiedTalmud.Catalog

namespace Talmud.OvenResidue
open Catalog

/- SOURCE: Moed Katan 17a:21.
MODELING: Illustrate Samuel’s oven comparison as retention of a positive residue. No claim about the legal effect of lifting a ban. -/

def image (p : Person) (total : Nat) (removed : Nat) (left : Nat) := p=«shmuel-(amora)» ∧ total=removed+left ∧ 0<left

theorem removalBound (total : Nat) (removed : Nat) (left : Nat) : image «shmuel-(amora)» total removed left → removed+1≤total := by
  unfold image at *
  grind

theorem lastTrace (total : Nat) (removed : Nat) (left : Nat) : image «shmuel-(amora)» total removed left → (removed+1=total ↔ left=1) := by
  unfold image at *
  grind

end Talmud.OvenResidue
