import VerifiedTalmud.Catalog

namespace Talmud.CisternInspection
open Catalog

/- SOURCE: Beitzah 25b:16.
MODELING: Judah’s instruction orders descent before inspection. Consider whether the two steps can finish by an illustrative deadline, assuming distinct ordered instants. -/

def sequence (p : Person) (descent : Nat) (inspection : Nat) (deadline : Nat) := p=«rabbi-yehudah-b-ilai» ∧ descent<inspection ∧ inspection≤deadline

theorem opportunity (descent : Nat) (deadline : Nat) : (∃ t, sequence «rabbi-yehudah-b-ilai» descent t deadline) ↔ descent<deadline := by
  unfold sequence
  constructor
  · rintro ⟨t,h⟩; grind
  · intro h; exact ⟨deadline,by grind⟩

theorem lastOpportunity (descent : Nat) (inspection : Nat) (deadline : Nat) : sequence «rabbi-yehudah-b-ilai» descent inspection deadline → deadline=descent+1 → inspection=deadline := by
  unfold sequence at *
  grind

end Talmud.CisternInspection
