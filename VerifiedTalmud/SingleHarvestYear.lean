import VerifiedTalmud.Catalog

namespace Talmud.SingleHarvestYear
open Catalog

/- SOURCE: Rosh Hashanah 15b:3–5.
MODELING: Index formation by dates within Shevat using 15 as the boundary. Compare assignment to the old year under the general rule with Nehemiah's single crop exception. Leave the fifteenth unassigned. -/

def previous (day : Nat) := day<15

def qualified (p : Person) (day : Nat) (single : Prop) := p=«rabbi-nehemiyah» ∧ day<15 ∧ ¬single

theorem disputedDateClass (day : Nat) (single : Prop) : ¬(previous day ↔ qualified «rabbi-nehemiyah» day single) ↔ day<15 ∧ single := by
  unfold previous qualified at *
  grind

theorem earlierFormation (day : Nat) (single : Prop) : qualified «rabbi-nehemiyah» day single → ∀ n : Nat, n≤day → qualified «rabbi-nehemiyah» n single := by
  unfold qualified at *
  grind

end Talmud.SingleHarvestYear
