import VerifiedTalmud.Catalog

namespace Talmud.SuspiciousLoanCases
open Catalog

/- SOURCE: Sanhedrin 32b:2–4.
MODELING: Compare the two explanations of the requirement of inquiry in the admission or loan domain only. Pappa subdivides this domain by suspected deception, in accord with Resh Lakish's textual distinction. -/

def ordinary (p : Person) (loan : Prop) := p=rava ∧ loan

def unexamined (p : Person) (loan : Prop) (suspicious : Prop) := p=«rav-pappa» ∧ loan ∧ ¬suspicious

theorem distinguishingClaim (loan : Prop) (suspicious : Prop) : ordinary rava loan ∧ ¬unexamined «rav-pappa» loan suspicious ↔ loan ∧ suspicious := by
  unfold ordinary unexamined at *
  grind

theorem roleOfSuspicion (loan : Prop) : ¬(unexamined «rav-pappa» loan True ↔ unexamined «rav-pappa» loan False) ↔ ordinary rava loan := by
  unfold ordinary unexamined at *
  grind

end Talmud.SuspiciousLoanCases
