import VerifiedTalmud.Catalog

namespace Talmud.OccupancyRent
open Catalog

/- SOURCE: Bava Metzia 64b:3–4.
MODELING: Consider unauthorized use of a courtyard in the two matched cases, ordinary rent on both sides or neither. Model Nahman’s lender qualification against the narrow reading proposed in the question. -/

def pays (p : Person) (loan market : Prop) := market ∨ (p=«rav-nachman-b-yaakov» ∧ loan)

theorem newCase (l m : Prop) : pays «rav-nachman-b-yaakov» l m ∧ ¬m ↔ l ∧ ¬m := by
  unfold pays at *
  grind

theorem diagnosis (m : Prop) : (∀ l, pays «rav-nachman-b-yaakov» l m → l) ↔ ¬m := by
  unfold pays
  constructor
  · intro h; specialize h False; grind
  · grind

end Talmud.OccupancyRent
