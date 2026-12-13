import VerifiedTalmud.Catalog

namespace Talmud.ShepherdComparison
open Catalog

/- SOURCE: Yevamot 16a:12.
MODELING: Interpret Akiva's even as introducing a lower rhetorical standard. These numbers encode a hypothetical ordering only. -/

def reply (p : Person) (rank : Nat) (sheep : Nat) (cattle : Nat) := p=Person.akiva ∧ rank<sheep ∧ sheep<cattle

theorem strengthOfTheReply (rank : Nat) (sheep : Nat) (cattle : Nat) : reply Person.akiva rank sheep cattle → rank+2≤cattle := by
  unfold reply at *
  grind

theorem weaknessOfTheObjection (rank : Nat) (cattle : Nat) : (∃ n : Nat, reply Person.akiva rank n cattle) ↔ rank+2≤cattle := by
  unfold reply
  constructor
  · grind
  · intro h; exact ⟨rank+1, by grind⟩

end Talmud.ShepherdComparison
