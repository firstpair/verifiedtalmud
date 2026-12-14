import VerifiedTalmud.Catalog

namespace Talmud.FutureAssetLimit
open Catalog

/- SOURCE: Bava Batra 127b:9–11.
MODELING: Compare the timing objection to transfer with Meir's response as limited by the final case. Incapacity marks the point at which the proposed transfer cannot operate. -/

def later (testimony : Nat) (arrival : Nat) := testimony<arrival

def blocked (p : Person) (arrival : Nat) (incapacity : Nat) := p=«rabbi-meir» ∧ incapacity≤arrival

theorem remainingCase (testimony : Nat) (arrival : Nat) (incapacity : Nat) : testimony<incapacity → blocked «rabbi-meir» arrival incapacity → later testimony arrival := by
  unfold later blocked at *
  grind

theorem intermediateAsset (testimony : Nat) (incapacity : Nat) : (∃ n : Nat, later testimony n ∧ ¬blocked «rabbi-meir» n incapacity) ↔ testimony+1<incapacity := by
  unfold later blocked
  constructor
  · grind
  · intro h; exact ⟨testimony+1, by grind⟩

end Talmud.FutureAssetLimit
