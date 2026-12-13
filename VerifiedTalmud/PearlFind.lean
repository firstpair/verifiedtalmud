import VerifiedTalmud.Catalog

namespace Talmud.PearlFind
open Catalog

/- SOURCE: Nedarim 50b:2.
MODELING: Gamda paid four dinars and received all the pearls. Treat their combined value and any additional residual value as unknown integer dinars. No historical appraisal is supplied. -/

def surplus (p : Person) (pearls : Nat) (residual : Nat) := p=«rav-gamda» ∧ (4<pearls+residual)

theorem criterion (pearls : Nat) (residual : Nat) (h : residual=0) : surplus «rav-gamda» pearls residual ↔ 5≤pearls := by
  unfold surplus at *
  grind

theorem consequence (pearls : Nat) (residual : Nat) : surplus «rav-gamda» pearls residual ∧ ¬surplus «rav-gamda» pearls 0 ↔ pearls≤4 ∧ 4-pearls<residual := by
  unfold surplus at *
  grind

end Talmud.PearlFind
