import VerifiedTalmud.Catalog

namespace Talmud.CrownProcession
open Catalog

/- SOURCE: Sotah 13a:4–5.
MODELING: Jacob’s procession. Treat Joseph’s already displayed crown as included in the reported thirty-six. Distinguish the alternative supplementary count. -/

def display (p : Person) (initial : Nat) (added : Nat) (total : Nat) := p=«joseph» ∧ initial=1 ∧ total=36 ∧ total=initial+added

theorem additionalHonors (initial : Nat) (added : Nat) (total : Nat) : display «joseph» initial added total → added=35 := by
  unfold display at *
  grind

theorem alternativeCount (initial : Nat) (added : Nat) (total : Nat) : display «joseph» initial added total → initial+36=total+1 := by
  unfold display at *
  grind

end Talmud.CrownProcession
