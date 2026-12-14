import VerifiedTalmud.Catalog

namespace Talmud.ExcessReading
open Catalog

/- SOURCE: Makkot 23a:14.
MODELING: Compare the initially proposed restriction of the prohibition with the reading of the independent negative phrase. Only the scope of the prohibition is modeled. -/

def narrow (excess : Prop) (substantial : Prop) := excess ∧ substantial

def full (excess : Prop) := excess

theorem additionalCases (excess : Prop) (substantial : Prop) : full excess ∧ ¬narrow excess substantial ↔ excess ∧ ¬substantial := by
  unfold narrow full at *
  grind

theorem redundancyCondition (xs : Nat → Prop) (large : Nat → Prop) : (∀ i, narrow (xs i) (large i) ↔ full (xs i)) ↔ ∀ i, xs i → large i := by
  unfold narrow full at *
  grind

end Talmud.ExcessReading
