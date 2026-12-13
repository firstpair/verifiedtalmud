import VerifiedTalmud.Catalog

namespace Talmud.TestimonyReform
open Catalog

/- SOURCE: Beitzah 5a:1–6.
MODELING: Model Rabban Johanan ben Zakkai’s change in the window for testimony as a half-open interval through daylight. A distinct vote lifting the egg restriction remains a separate premise for Rav Yosef. -/

def gained (p : Person) (t afternoon dusk : Nat) :=
 p=«rabban-yochanan-b-zakkai» ∧ t<dusk ∧ ¬(t<afternoon)
def objection (p : Person) (newVote : Prop) := p=«rav-yosef-b-chiyya» ∧ ¬newVote

theorem window (m d : Nat) : (∃ t, gained «rabban-yochanan-b-zakkai» t m d) ↔ m<d := by
  unfold gained
  constructor
  · rintro ⟨t,h⟩; grind
  · intro h; exact ⟨m,rfl,h,by omega⟩

theorem independent (m d : Nat) (h : m<d) : gained «rabban-yochanan-b-zakkai» m m d ∧ objection «rav-yosef-b-chiyya» False := by
  unfold gained objection at *
  grind

end Talmud.TestimonyReform
