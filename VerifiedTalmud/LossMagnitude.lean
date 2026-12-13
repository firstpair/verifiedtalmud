import VerifiedTalmud.Catalog

namespace Talmud.LossMagnitude
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 1:8:7.
MODELING: Model Yose ben Abun's contrast of substantial and small losses with an unspecified positive cutoff. Wood is the smaller cost of separate burning. -/

def contrast (p : Person) (loss : Nat) (threshold : Nat) (wood : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ wood<threshold ∧ threshold≤loss

theorem necessaryCostOrdering (loss : Nat) (threshold : Nat) (wood : Nat) : contrast «rebbi-yose-b-rebbu-abun» loss threshold wood → wood<loss ∧ threshold>0 := by
  unfold contrast at *
  grind

theorem smallestPossibleCutoff (loss : Nat) (threshold : Nat) (wood : Nat) : contrast «rebbi-yose-b-rebbu-abun» loss threshold wood → contrast «rebbi-yose-b-rebbu-abun» loss (wood+1) wood := by
  unfold contrast at *
  grind

end Talmud.LossMagnitude
