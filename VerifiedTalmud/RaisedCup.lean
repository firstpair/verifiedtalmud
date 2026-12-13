import VerifiedTalmud.Catalog

namespace Talmud.RaisedCup
open Catalog

/- SOURCE: Berakhot 51b:2.
MODELING: The one-handbreadth minimum alongside Aha’s proof of lifting. Contrast positive elevation alone with the minimum in finer units. -/

def lift (p : Person) (height : Nat) := p=«rabbi-aha-b-rabbi-hanina» ∧ height>0

def measure (height : Nat) (unit : Nat) := height≥unit

theorem unspecifiedHeight (height : Nat) (unit : Nat) : lift «rabbi-aha-b-rabbi-hanina» height → ¬measure height unit → unit≥2 := by
  unfold lift measure at *
  grind

theorem alignedScales (height : Nat) (unit : Nat) : unit=1 → (lift «rabbi-aha-b-rabbi-hanina» height ↔ measure height unit) := by
  unfold lift measure at *
  grind

end Talmud.RaisedCup
