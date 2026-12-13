import VerifiedTalmud.Catalog

namespace Talmud.ReversingTraditions
open Catalog

/- SOURCE: Bava Kamma 96b:16–17.
MODELING: In the second answer model reversal by a strict preponderance of competing reports, holding their weights equal. Compare to the first explanation that Rav learned the text differently. No general voting rule is inferred. -/

def switch (p : Person) (lone : Nat) (opposed : Nat) := p=rav ∧ lone<opposed

theorem tieVersusMajority (lone : Nat) (opposed : Nat) (extra : Nat) : lone=1 → opposed=1 → (¬switch rav lone opposed ∧ switch rav lone (opposed+extra) ↔ 0<extra) := by
  unfold switch at *
  grind

theorem pivotalReport (lone : Nat) (opposed : Nat) : switch rav lone (opposed+1) ∧ ¬switch rav lone opposed ↔ lone=opposed := by
  unfold switch at *
  grind

end Talmud.ReversingTraditions
