import VerifiedTalmud.Catalog

namespace Talmud.PermittedArrival
open Catalog

/- SOURCE: Yevamot 19b:12–13.
MODELING: Shimon’s reason is that the arriving brother never encountered a prohibited interval. Model an initial bar ending at a fixed tick, with arrival at the endpoint allowed. Do not decide the Rabbis’ competing argument. -/

def neverBarred (p : Person) (arrival : Nat) (endsAt : Nat) := p=«shimon-bar-yochai» ∧ (endsAt≤arrival)

theorem criterion (arrival : Nat) (endsAt : Nat) : ¬neverBarred «shimon-bar-yochai» arrival endsAt ∧ neverBarred «shimon-bar-yochai» (arrival+1) endsAt ↔ arrival+1=endsAt := by
  unfold neverBarred at *
  grind

theorem consequence (arrival : Nat) (endsAt : Nat) (n : Nat) (h : neverBarred «shimon-bar-yochai» arrival endsAt) : neverBarred «shimon-bar-yochai» (arrival+n) endsAt := by
  unfold neverBarred at *
  grind

end Talmud.PermittedArrival
