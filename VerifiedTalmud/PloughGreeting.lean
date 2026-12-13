import VerifiedTalmud.Catalog

namespace Talmud.PloughGreeting
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 4:3:3.
MODELING: Samuel bar Nahman reassigns the passers-by and the addressee in the verse. Test whether the verse could directly support the challenge about greeting a ploughman. No independent ruling on labor. -/

def applies (p : Person) (sameSpeakers : Prop) (sameAudience : Prop) (norm : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ (sameSpeakers ∧ sameAudience ∧ norm)

theorem criterion (sameSpeakers : Prop) (sameAudience : Prop) (norm : Prop) (h : norm) : ¬applies «rabbi-shmuel-b-nahmani» sameSpeakers sameAudience norm ↔ ¬sameSpeakers ∨ ¬sameAudience := by
  unfold applies at *
  grind

theorem consequence (sameSpeakers : Prop) (sameAudience : Prop) (norm : Prop) : applies «rabbi-shmuel-b-nahmani» sameSpeakers True norm ∧ ¬applies «rabbi-shmuel-b-nahmani» sameSpeakers sameAudience norm ↔ sameSpeakers ∧ norm ∧ ¬sameAudience := by
  unfold applies at *
  grind

end Talmud.PloughGreeting
