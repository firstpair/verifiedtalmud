import VerifiedTalmud.Catalog

namespace Talmud.BurialException
open Catalog

/- SOURCE: Makkot 12a:5.
MODELING: Resident denotes the specifically exempted exile. Restrict the general exclusion to those outside the stated exception. -/

def scope (p : Person) (resident : Prop) (buried : Prop) := p=«rabbi-abahu» ∧ (¬resident → ¬buried)

def special (resident : Prop) (buried : Prop) := resident → buried

theorem reconciliation (resident : Prop) (buried : Prop) : scope «rabbi-abahu» resident buried → special resident buried → (buried ↔ resident) := by
  unfold scope special at *
  grind

theorem unqualifiedRule (resident : Prop) (buried : Prop) : ¬buried → (¬special resident buried ↔ resident) := by
  unfold special at *
  grind

end Talmud.BurialException
