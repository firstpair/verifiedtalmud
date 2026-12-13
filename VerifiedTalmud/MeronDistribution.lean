import VerifiedTalmud.Catalog

namespace Talmud.MeronDistribution
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 9:7:2.
MODELING: Count the movable items in Eliezer's example as units, treating each amphora and each animal as one object without inferring equal values. Use the two attached land grants as grouping keys. -/

def report (p : Person) (sheep : Nat) (wine : Nat) (oil : Nat) := p=Person.eliezer ∧ sheep=100 ∧ wine=100 ∧ oil=100

def allocation (sheep : Nat) (wine : Nat) (oil : Nat) (north : Nat) (south : Nat) := north=sheep+wine ∧ south=oil

theorem differentMovableCounts (sheep : Nat) (wine : Nat) (oil : Nat) (north : Nat) (south : Nat) : report Person.eliezer sheep wine oil → allocation sheep wine oil north south → north=2*south ∧ north+south=300 := by
  unfold report allocation at *
  grind

theorem balancingTheCounts (sheep : Nat) (wine oil north south n : Nat) : report Person.eliezer sheep wine oil → allocation sheep wine oil north south → (north=south+2*n ↔ n=50) := by
  unfold report allocation at *
  grind

end Talmud.MeronDistribution
