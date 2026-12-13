import VerifiedTalmud.Catalog

namespace Talmud.LectureDeparture
open Catalog

/- SOURCE: Sanhedrin 11a:3.
MODELING: Rabbi’s request as a conditional on a compliant attendee. Hiyya’s departure and denial test the converse. -/

def request (p : Person) (ate : Prop) (left : Prop) := p=rabi ∧ (ate → left)

def account (p : Person) (ate : Prop) (left : Prop) := p=«rabbi-chiyya» ∧ left ∧ ¬ate

theorem noIdentification (ate : Prop) (left : Prop) : account «rabbi-chiyya» ate left → request rabi ate left ∧ ¬(left → ate) := by
  unfold request account at *
  grind

theorem uninformativeDeparture (left : Prop) : left → request rabi True left ∧ request rabi False left := by
  unfold request at *
  grind

end Talmud.LectureDeparture
