import VerifiedTalmud.Catalog

namespace Talmud.PortableVineyardQuestion
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 7:6:3.
MODELING: Test Judah bar Pazi's proposed two-by-two layout with a trailing fifth vine. Compare preserving the layout against imposing immobility as an additional requirement. Leave his question open. -/

def layout (p : Person) (rowA : Nat) (rowB : Nat) (tail : Nat) (pots : Nat) := p=«rabbi-yehudah-b-pazi» ∧ rowA=2 ∧ rowB=2 ∧ tail=1 ∧ pots=rowA+rowB+tail

def stationary (pots : Nat) (moved : Prop) := ¬moved ∧ pots=5

theorem whyDisplacementMatters (rowA : Nat) (rowB : Nat) (tail : Nat) (pots : Nat) (moved : Prop) : layout «rabbi-yehudah-b-pazi» rowA rowB tail pots → (¬stationary pots moved ↔ moved) := by
  unfold layout stationary at *
  grind

theorem countIsInadequate (rowA : Nat) (rowB : Nat) (tail : Nat) (pots : Nat) (moved : Prop) : stationary pots moved → rowA≠rowB → ¬layout «rabbi-yehudah-b-pazi» rowA rowB tail pots ∧ pots=5 := by
  unfold layout stationary at *
  grind

end Talmud.PortableVineyardQuestion
