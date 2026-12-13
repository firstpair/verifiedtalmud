import VerifiedTalmud.Catalog

namespace Talmud.AlleyGateReach
open Catalog

/- SOURCE: Bava Batra 12a:5–6.
MODELING: Compare importing the four-cubit boundary with possible crowd penetration deeper into the alley, the reason offered for Shmuel's ruling. Reach is an illustrative bound, not a fixed legal limit. -/

def fixed (distance : Nat) := distance≤4

def crowd (p : Person) (distance : Nat) (reach : Nat) := p=«shmuel-(amora)» ∧ distance≤reach

theorem additionalRange (distance : Nat) (reach : Nat) : crowd «shmuel-(amora)» distance reach ∧ ¬fixed distance ↔ 4<distance ∧ distance≤reach := by
  unfold fixed crowd at *
  grind

theorem minimalCounterexample (reach : Nat) : crowd «shmuel-(amora)» 5 reach ∧ ¬fixed 5 ↔ 4<reach := by
  unfold fixed crowd at *
  grind

end Talmud.AlleyGateReach
