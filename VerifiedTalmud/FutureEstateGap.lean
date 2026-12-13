import VerifiedTalmud.Catalog

namespace Talmud.FutureEstateGap
open Catalog

/- SOURCE: Kiddushin 78b:11–13.
MODELING: Ask when the gift argument can replace a special verse for firstborn recognition. Assume declaration while capable, capacity ending at the onset of the moribund state, and the sugya's restriction that even a prospective gift must vest while capable. -/

def ordinary (declaration : Nat) (receipt : Nat) (incapacity : Nat) := receipt≤declaration ∧ declaration<incapacity

def prospective (p : Person) (declaration : Nat) (receipt : Nat) (incapacity : Nat) := p=«rabbi-meir» ∧ declaration<incapacity ∧ receipt<incapacity

theorem scopeOfProspectiveConveyance (declaration : Nat) (receipt : Nat) (incapacity : Nat) : (prospective «rabbi-meir» declaration receipt incapacity ∧ ¬ordinary declaration receipt incapacity) ↔ declaration<receipt ∧ receipt<incapacity := by
  unfold ordinary prospective at *
  grind

theorem residualCase (declaration : Nat) (receipt : Nat) (incapacity : Nat) : declaration<incapacity → (¬ordinary declaration receipt incapacity ∧ ¬prospective «rabbi-meir» declaration receipt incapacity ↔ incapacity≤receipt) := by
  unfold ordinary prospective at *
  grind

end Talmud.FutureEstateGap
