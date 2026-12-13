import VerifiedTalmud.Catalog

namespace Talmud.TribalInterest
open Catalog

/- SOURCE: Jerusalem Talmud Orlah 2:1:15.
MODELING: Read Yohanan's rationale as a test within the stated mixtures. Concern means the priests insist on their portion. -/

def interest (p : Person) (concern : Prop) (lift : Prop) (heave : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (lift ↔ heave ∧ concern)

def blanket (lift : Prop) (heave : Prop) := lift ↔ heave

theorem effectOfRelinquishment (concern : Prop) (lift : Prop) (heave : Prop) : interest «rabbi-yochanan-b-napacha» concern lift heave ∧ ¬blanket lift heave ↔ heave ∧ ¬concern ∧ ¬lift := by
  unfold interest blanket at *
  grind

theorem whatNoLiftingReveals (concern : Prop) (lift : Prop) (heave : Prop) : interest «rabbi-yochanan-b-napacha» concern lift heave → concern → (¬lift ↔ ¬heave) := by
  unfold interest at *
  grind

end Talmud.TribalInterest
