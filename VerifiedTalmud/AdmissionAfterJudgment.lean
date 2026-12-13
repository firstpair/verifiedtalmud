import VerifiedTalmud.Catalog

namespace Talmud.AdmissionAfterJudgment
open Catalog

/- SOURCE: Makkot 3a:4–7.
MODELING: Distinguish admission of an adjudicated debt from retraction. Treat only the adjudicated case in the final proposal attributed to Rav. -/

def result (p : Person) (judgment : Prop) (self : Prop) (other : Prop) := p=rav ∧ (judgment → self ∧ ¬other)

def penalty (p : Person) (judgment : Prop) (self : Prop) (admission : Prop) := p=Person.akiva ∧ (admission ∧ ¬judgment → ¬self)

def transfer (self : Prop) (other : Prop) := ¬other → ¬self

theorem personalAdmission (judgment : Prop) (self : Prop) (other : Prop) : result rav judgment self other → judgment → ¬transfer self other := by
  unfold result transfer at *
  grind

theorem debtVersusPenalty (judgment : Prop) (self : Prop) (other : Prop) (admission : Prop) : result rav judgment self other → penalty Person.akiva judgment self admission → admission → (self ↔ judgment) ∧ (self → ¬other) := by
  unfold result penalty at *
  grind

end Talmud.AdmissionAfterJudgment
