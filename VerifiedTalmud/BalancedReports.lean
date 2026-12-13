import VerifiedTalmud.Catalog

namespace Talmud.BalancedReports
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 2:1:13.
MODELING: Count each line of transmission once as in the two against two response. Joshia’s supportive line is separated from the remaining reports. This models the balance alone. -/

def balanced (p : Person) (yesVotes : Nat) (noVotes : Nat) := p=«rebbi-joshia-b-rebbi-yannai» ∧ yesVotes+1=noVotes

theorem marginalReport (yesVotes : Nat) (noVotes : Nat) : balanced «rebbi-joshia-b-rebbi-yannai» yesVotes noVotes → yesVotes<noVotes ∧ ¬balanced «rebbi-joshia-b-rebbi-yannai» (yesVotes+1) noVotes := by
  unfold balanced at *
  grind

theorem fourReports (yesVotes : Nat) (noVotes : Nat) : balanced «rebbi-joshia-b-rebbi-yannai» yesVotes noVotes ∧ yesVotes+1+noVotes=4 ↔ yesVotes=1 ∧ noVotes=2 := by
  unfold balanced at *
  grind

end Talmud.BalancedReports
