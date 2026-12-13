import VerifiedTalmud.Catalog

namespace Talmud.BarleyProfit
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 9:5:4.
MODELING: Use the bracketed attribution of the two profit rules. Compare positive gains with actual sharing, without prescribing equal shares. -/

def single (p : Person) (gain : Nat) (agent : Nat) (owner : Nat) := p=«rabbi-meir» ∧ agent=gain ∧ owner=0

def splitGain (p : Person) (gain : Nat) (agent : Nat) (owner : Nat) := p=«rabbi-yehudah-b-ilai» ∧ gain=agent+owner ∧ 0<owner ∧ 0<agent

theorem disjointAwards (gain : Nat) (agent : Nat) (owner : Nat) : splitGain «rabbi-yehudah-b-ilai» gain agent owner → agent<gain ∧ ¬single «rabbi-meir» gain agent owner := by
  unfold single splitGain at *
  grind

theorem possiblePartition (gain : Nat) : (∃ x : Nat, splitGain «rabbi-yehudah-b-ilai» gain 1 x) ↔ 2≤gain := by
  unfold splitGain
  constructor
  · rintro ⟨x,h⟩; grind
  · intro h; exact ⟨gain-1, by grind⟩

end Talmud.BarleyProfit
