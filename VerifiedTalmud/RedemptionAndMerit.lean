import VerifiedTalmud.Catalog

namespace Talmud.RedemptionAndMerit
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 1:1:13.
MODELING: Use the closing interpretation transmitted in the name of Joshua ben Levi. Read hastening as strictly earlier on a discrete clock and do not equate merit with a particular act. -/

def schedule (p : Person) (appointed : Nat) (actual : Nat) (worthy : Prop) := p=«rabbi-yehoshua-b-levi» ∧ ((worthy ∧ actual<appointed) ∨ (¬worthy ∧ actual=appointed))

theorem boundedDelay (appointed : Nat) (actual : Nat) (worthy : Prop) : schedule «rabbi-yehoshua-b-levi» appointed actual worthy → actual≤appointed ∧ (actual=appointed ↔ ¬worthy) := by
  unfold schedule at *
  grind

theorem earlierPossibilities (appointed : Nat) : (∃ t, schedule «rabbi-yehoshua-b-levi» appointed t True) ↔ 0<appointed := by
  unfold schedule
  constructor
  · rintro ⟨t, ht⟩; grind
  · intro h; exact ⟨0, rfl, Or.inl ⟨trivial,h⟩⟩

end Talmud.RedemptionAndMerit
