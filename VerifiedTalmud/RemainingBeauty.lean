import VerifiedTalmud.Catalog

namespace Talmud.RemainingBeauty
open Catalog

/- SOURCE: Bava Metzia 84a:7.
MODELING: Read Yohanan's claim of being the remaining representative of a group under the English singular reading. Track cardinality only, with no claims about the simile as measurement. -/

def survivor (p : Person) (former : Nat) (remaining : Nat) (lost : Nat) := p=«rabbi-yochanan-b-napacha» ∧ remaining=1 ∧ former=remaining+lost

theorem majorityLost (former : Nat) (remaining : Nat) (lost : Nat) : survivor «rabbi-yochanan-b-napacha» former remaining lost → (remaining<lost ↔ 3≤former) := by
  unfold survivor at *
  grind

theorem aUniqueRepresentativeNeedNotImplyLoss (former : Nat) (remaining : Nat) (lost : Nat) : survivor «rabbi-yochanan-b-napacha» former remaining lost → (0<lost ↔ 1<former) := by
  unfold survivor at *
  grind

end Talmud.RemainingBeauty
