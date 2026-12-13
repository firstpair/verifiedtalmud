import VerifiedTalmud.Catalog

namespace Talmud.MajorityOfferings
open Catalog

/- SOURCE: Horayot 3a:8.
MODELING: Alternative interpretation of Shimon’s two obligations following a majority. Count liable groups rather than animals. -/

def ruling (p : Person) (actors : Nat) (total : Nat) (court : Nat) (publicCount : Nat) := p=«shimon-bar-yochai» ∧ actors≤total ∧ (total<2*actors → court=1 ∧ publicCount=1)

theorem bothGroups (actors : Nat) (total : Nat) (court : Nat) (publicCount : Nat) : ruling «shimon-bar-yochai» actors total court publicCount → total-actors<actors → court+publicCount=2 := by
  unfold ruling at *
  grind

theorem excludingMajority (actors : Nat) (total : Nat) (court : Nat) (publicCount : Nat) : ruling «shimon-bar-yochai» actors total court publicCount → court+publicCount=1 → actors≤total-actors := by
  unfold ruling at *
  grind

end Talmud.MajorityOfferings
