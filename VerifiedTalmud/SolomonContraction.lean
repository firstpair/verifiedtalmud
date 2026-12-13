import VerifiedTalmud.Catalog

namespace Talmud.SolomonContraction
open Catalog

/- SOURCE: Sanhedrin 20b:15–19.
MODELING: Use the sequence in Reish Lakish's account of Solomon's reign, with the disputed final object treated as a single stage before any possible restoration. -/

def stages (p : Person) (upper : Nat) (lower : Nat) (israel : Nat) (city : Nat) (bed : Nat) (lastStage : Nat) := p=«king-solomon» ∧ upper<lower ∧ lower<israel ∧ israel<city ∧ city<bed ∧ bed<lastStage

theorem minimumSequence (upper : Nat) (lower : Nat) (israel : Nat) (city : Nat) (bed : Nat) (lastStage : Nat) : stages «king-solomon» upper lower israel city bed lastStage → upper+5≤lastStage := by
  unfold stages at *
  grind

theorem tightSequence (upper : Nat) (lower : Nat) (israel : Nat) (city : Nat) (bed : Nat) (lastStage : Nat) : stages «king-solomon» upper lower israel city bed lastStage → lastStage=upper+5 → city=israel+1 ∧ city+2=lastStage := by
  unfold stages at *
  grind

end Talmud.SolomonContraction
