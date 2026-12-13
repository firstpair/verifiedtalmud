import VerifiedTalmud.Catalog

namespace Talmud.LimitedBurden
open Catalog

/- SOURCE: Menachot 109a:8–10.
MODELING: Rava reads both the gift and ascetic undertaking as bounded by effort to reach the house of Onias. Use hypothetical ordered travel costs, without conferring sanctuary status. -/

def limitedBurden (p : Person) (near : Nat) (temple : Nat) (budget : Nat) := p=rava ∧ (near≤budget ∧ ¬temple≤budget)

theorem criterion (near : Nat) (temple : Nat) (budget : Nat) (h : limitedBurden rava near temple budget) : near<temple := by
  unfold limitedBurden at *
  grind

theorem consequence (near : Nat) (temple : Nat) : limitedBurden rava near temple near ↔ near<temple := by
  unfold limitedBurden at *
  grind

end Talmud.LimitedBurden
