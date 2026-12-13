import VerifiedTalmud.Catalog

namespace Talmud.UnknownActs
open Catalog

/- SOURCE: Sanhedrin 62a:23–24.
MODELING: The proposed resolution of Rava’s double-unawareness dilemma counts a single offering across a positive number of acts. Compare separate counting conditionally on the proposed interpretation. -/

def unknownActs (p : Person) (acts : Nat) (offerings : Nat) := p=rava ∧ (0<acts ∧ offerings=1)

theorem criterion (acts : Nat) (offerings : Nat) (h : unknownActs rava acts offerings) : offerings<acts ↔ 2≤acts := by
  unfold unknownActs at *
  grind

theorem consequence (acts : Nat) (offerings : Nat) (h : unknownActs rava acts offerings) : offerings+(acts-1)=acts := by
  unfold unknownActs at *
  grind

end Talmud.UnknownActs
