import VerifiedTalmud.Catalog

namespace Talmud.OutsideMajority
open Catalog

/- SOURCE: Bekhorot 27a:6.
MODELING: Samuel’s majority rule for teruma from outside the land. Use comparable integer units in an ordinary and a sacred component. No generalization to local produce. -/

def annulled (p : Person) (ordinary sacred : Nat) := p=«shmuel-(amora)» ∧ ordinary>sacred

theorem fraction (a b : Nat) : annulled «shmuel-(amora)» a b ↔ (a+b)/2<a := by
  unfold annulled at *
  grind

theorem first (a b k : Nat) (h : ¬annulled «shmuel-(amora)» a b) : ¬annulled «shmuel-(amora)» (a+k) b ∧ annulled «shmuel-(amora)» (a+k+1) b ↔ k=b-a := by
  unfold annulled at *
  grind

end Talmud.OutsideMajority
