import VerifiedTalmud.Catalog

namespace Talmud.BorrowedWhites
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 4:7:1.
MODELING: Shimon ben Gamliel’s account. Count one borrowed white garment for each participant including owners and one immersion per garment. -/

def practice (p : Person) (owners : Nat) (others : Nat) (borrowed : Nat) (immersed : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ borrowed=owners+others ∧ immersed=borrowed

theorem ownersContribution (owners : Nat) (others : Nat) (borrowed : Nat) (immersed : Nat) : practice «rabban-shimon-b-gamliel-(ii)» owners others borrowed immersed → (immersed>others ↔ owners>0) := by
  unfold practice at *
  grind

theorem noOwnershipInference (borrowed : Nat) : practice «rabban-shimon-b-gamliel-(ii)» borrowed 0 borrowed borrowed ∧ practice «rabban-shimon-b-gamliel-(ii)» 0 borrowed borrowed borrowed := by
  unfold practice at *
  grind

end Talmud.BorrowedWhites
