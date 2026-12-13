import VerifiedTalmud.Catalog

namespace Talmud.LambAnalogy
open Catalog

/- SOURCE: Chullin 74b:12–14.
MODELING: Test the three features in Ashi’s proposed extension of the Paschal analogy, before the rejoinder from repetition. -/

def test (p : Person) (male : Prop) (intact : Prop) (young : Prop) (redeemable : Prop) := p=«rav-ashi» ∧ (redeemable → male ∧ intact ∧ young)

def one (male : Prop) (redeemable : Prop) := redeemable → male

theorem counterexamples (male : Prop) (intact : Prop) (young : Prop) (redeemable : Prop) : redeemable → (¬test «rav-ashi» male intact young redeemable ↔ ¬male ∨ ¬intact ∨ ¬young) := by
  unfold test at *
  grind

theorem partialTransfer (male : Prop) (intact : Prop) (young : Prop) (redeemable : Prop) : one male redeemable ∧ ¬test «rav-ashi» male intact young redeemable ↔ redeemable ∧ male ∧ (¬intact ∨ ¬young) := by
  unfold test one at *
  grind

end Talmud.LambAnalogy
