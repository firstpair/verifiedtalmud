import VerifiedTalmud.Catalog

namespace Talmud.SaltPhrasePair
open Catalog

/- SOURCE: Menachot 21a:15.
MODELING: Isolate the two rejected possibilities. Assume the word for salt excludes brine alone and the verb excludes an excessive application. No quantity specified. -/

def material (brine : Prop) := ¬brine

def action (excess : Prop) := ¬excess

theorem separateRestrictions (brine : Prop) (excess : Prop) : ¬(material brine ↔ action excess) ↔ (brine ∧ ¬excess) ∨ (excess ∧ ¬brine) := by
  unfold material action at *
  grind

theorem independentTerms (brine : Prop) (excess : Prop) : (material brine ∧ action excess → ¬(brine ∨ excess)) ∧ (material False ∧ ¬action True) ∧ (action False ∧ ¬material True) := by
  unfold material action at *
  grind

end Talmud.SaltPhrasePair
