import VerifiedTalmud.Catalog

namespace Talmud.AstrologicalLimit
open Catalog

/- SOURCE: Nedarim 32a:9.
MODELING: Treat Abraham's reported astrological reading as a one-son upper bound. The reply rejects its authority. Do not infer an actual family count beyond the speech. -/

def prediction (p : Person) (born : Nat) (future : Nat) (total : Nat) := p=«abraham» ∧ total=born+future ∧ total≤1

theorem exhaustedProjection (born : Nat) (future : Nat) (total : Nat) : prediction «abraham» born future total → 0<born → born=1 ∧ future=0 := by
  unfold prediction at *
  grind

theorem whatRejectionPermits (born : Nat) (future : Nat) (total : Nat) : total=born+future → 0<future → (prediction «abraham» born future total ↔ born=0 ∧ future=1) := by
  unfold prediction at *
  grind

end Talmud.AstrologicalLimit
