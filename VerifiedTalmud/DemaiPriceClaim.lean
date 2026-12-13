import VerifiedTalmud.Catalog

namespace Talmud.DemaiPriceClaim
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 2:1:4.
MODELING: In the objection to the report of Shmuel, suppose each genuine demai gift is claimed once, any other claims concern certain produce, and payments have a common unit value. Do not assume deception actually occurs. -/

def payment (p : Person) (trueCount : Nat) (uncertainCount : Nat) (claims : Nat) := p=«shmuel-(amora)» ∧ uncertainCount≤claims ∧ claims≤trueCount+uncertainCount

theorem exposureBound (trueCount : Nat) (uncertainCount : Nat) (claims : Nat) : payment «shmuel-(amora)» trueCount uncertainCount claims → claims-uncertainCount≤trueCount ∧ (claims-uncertainCount=trueCount ↔ claims=trueCount+uncertainCount) := by
  unfold payment at *
  grind

theorem incentiveRequiresStock (trueCount : Nat) (uncertainCount : Nat) : (∃ n : Nat, payment «shmuel-(amora)» trueCount uncertainCount n ∧ uncertainCount<n) ↔ 0<trueCount := by
  unfold payment
  constructor
  · grind
  · intro h
    exact ⟨uncertainCount+1,by grind⟩

end Talmud.DemaiPriceClaim
