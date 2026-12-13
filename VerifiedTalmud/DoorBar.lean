import VerifiedTalmud.Catalog

namespace Talmud.DoorBar
open Catalog

/- SOURCE: Beitzah 40a:9.
MODELING: Rav Huna’s initial answer about hanging the meat, before subsequent clarification. Allow temporarily incomplete or conflicting testimony. -/

def answer (p : Person) (guest : Prop) (host : Prop) (take : Prop) := p=«rav-huna» ∧ (guest → take) ∧ (host → ¬take)

theorem determinateAnswer (guest : Prop) (host : Prop) (take : Prop) : answer «rav-huna» guest host take → guest ∨ host → (take ↔ guest) := by
  unfold answer at *
  grind

theorem conflictingClaims (guest : Prop) (host : Prop) : (∃ d : Prop, answer «rav-huna» guest host d) ↔ ¬(guest ∧ host) := by
  unfold answer
  constructor
  · rintro ⟨d,h⟩; grind
  · intro h; exact ⟨guest,by grind⟩

end Talmud.DoorBar
