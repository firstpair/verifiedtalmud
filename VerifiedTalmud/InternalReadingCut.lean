import VerifiedTalmud.Catalog

namespace Talmud.InternalReadingCut
open Catalog

/- SOURCE: Megillah 22a:12.
MODELING: Yehoshua ben Levi's two three-verse minima are applied to an internal division within one paragraph, with no overlap or skipping. -/

def legal (p : Person) (length : Nat) (cut : Nat) := p=«rabbi-yehoshua-b-levi» ∧ 3≤cut ∧ cut+3≤length

theorem existenceBound (length : Nat) : (∃ c : Nat, legal «rabbi-yehoshua-b-levi» length c) ↔ 6≤length := by
  unfold legal
  constructor
  · grind
  · intro h
    exact ⟨3,by grind⟩

theorem firstFlexibleLength (length : Nat) (cut : Nat) : (length=6 → (legal «rabbi-yehoshua-b-levi» length cut ↔ cut=3)) ∧ (legal «rabbi-yehoshua-b-levi» length 3 ∧ legal «rabbi-yehoshua-b-levi» length 4 ↔ 7≤length) := by
  unfold legal at *
  grind

end Talmud.InternalReadingCut
