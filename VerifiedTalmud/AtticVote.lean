import VerifiedTalmud.Catalog

namespace Talmud.AtticVote
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:4:1.
MODELING: Hananiah’s upper room identifies the sitting. Count only the two houses’ votes. No inference about the host’s own vote. -/

def sitting (p : Person) (shammaiVotes : Nat) (hillelVotes : Nat) (total : Nat) := p=«hananyah-b-hizkiyah-b-garon» ∧ shammaiVotes>hillelVotes ∧ total=shammaiVotes+hillelVotes

theorem minimumMajority (shammaiVotes : Nat) (hillelVotes : Nat) (total : Nat) : sitting «hananyah-b-hizkiyah-b-garon» shammaiVotes hillelVotes total → total≥2*hillelVotes+1 := by
  unfold sitting at *
  grind

theorem changedBallot (shammaiVotes : Nat) (hillelVotes : Nat) (total : Nat) : sitting «hananyah-b-hizkiyah-b-garon» shammaiVotes hillelVotes total → (shammaiVotes-1≤hillelVotes+1 ↔ total≤2*hillelVotes+2) := by
  unfold sitting at *
  grind

end Talmud.AtticVote
