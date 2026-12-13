import VerifiedTalmud.Catalog

namespace Talmud.PotentialEligibility
open Catalog

/- SOURCE: Pesachim 62a:1–4.
MODELING: Compare Rabbah's present eligibility with Ḥisda's inclusion of an obligated person able to become eligible. Do not transfer these assignments to the guest analogy. -/

def potentialEligibility (p : Person) (current : Prop) (obligated : Prop) (possible : Prop) :=
 (p=«rabbah-b-nachmani» ∧ (current)) ∨ (p=«rav-chisda» ∧ (current ∨ (obligated ∧ possible)))

theorem contrast (current : Prop) (obligated : Prop) (possible : Prop) : potentialEligibility «rav-chisda» current obligated possible ∧ ¬potentialEligibility «rabbah-b-nachmani» current obligated possible ↔ ¬current ∧ obligated ∧ possible := by
  have ne : «rabbah-b-nachmani» ≠ «rav-chisda» := by decide
  unfold potentialEligibility; grind

theorem intersection (current : Prop) (obligated : Prop) (possible : Prop) : ¬potentialEligibility «rabbah-b-nachmani» current obligated possible ∧ ¬potentialEligibility «rav-chisda» current obligated possible ↔ ¬current ∧ (¬obligated ∨ ¬possible) := by
  have ne : «rabbah-b-nachmani» ≠ «rav-chisda» := by decide
  unfold potentialEligibility; grind

end Talmud.PotentialEligibility
