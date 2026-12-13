import VerifiedTalmud.Catalog

namespace Talmud.IncreasedGrant
open Catalog

/- SOURCE: Jerusalem Talmud Peah 8:8:6.
MODELING: Samuel is told to give the poor man more despite the meal. Model an integral grant out of a fixed available purse without asserting the actual amount. -/

def increase (p : Person) (original : Nat) (grant : Nat) (fund : Nat) (remaining : Nat) := p=«shmuel-(amora)» ∧ original<grant ∧ grant+remaining=fund

theorem reserveCost (original : Nat) (grant : Nat) (fund : Nat) (remaining : Nat) : increase «shmuel-(amora)» original grant fund remaining → remaining+1≤fund-original := by
  unfold increase at *
  grind

theorem tightPurse (original : Nat) (grant : Nat) (remaining : Nat) : increase «shmuel-(amora)» original grant (original+1) remaining → remaining=0 ∧ grant=original+1 := by
  unfold increase at *
  grind

end Talmud.IncreasedGrant
