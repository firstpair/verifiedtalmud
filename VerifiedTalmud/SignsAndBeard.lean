import VerifiedTalmud.Catalog

namespace Talmud.SignsAndBeard
open Catalog

/- SOURCE: Yevamot 80b:7.
MODELING: Use a nonempty finite inventory of signs. Beard denotes the specified two-hair condition. Compare only the logical count requirements in this discussion. -/

def huna (p : Person) (found : Nat) (total : Nat) := p=«rav-huna» ∧ found=total

def yohanan (p : Person) (found : Nat) (total : Nat) (beard : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((beard ∧ found=total) ∨ (¬beard ∧ 0<found))

theorem strictlyPartialEvidence (found : Nat) (total : Nat) (beard : Prop) : 0<total → found≤total → (¬(huna «rav-huna» found total ↔ yohanan «rabbi-yochanan-b-napacha» found total beard) ↔ ¬beard ∧ 0<found ∧ found<total) := by
  unfold huna yohanan at *
  grind

theorem smallestInventoryAdmittingDisagreement (total : Nat) (beard : Prop) : 0<total → ((∃ n : Nat, n≤total ∧ yohanan «rabbi-yochanan-b-napacha» n total beard ∧ ¬huna «rav-huna» n total) ↔ 2≤total ∧ ¬beard) := by
  unfold yohanan huna
  intro h
  constructor
  · grind
  · intro h2
    exact ⟨1,by grind⟩

end Talmud.SignsAndBeard
