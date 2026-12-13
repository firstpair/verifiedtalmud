import VerifiedTalmud.Catalog

namespace Talmud.MarketQualification
open Catalog

/- SOURCE: Bava Batra 22a:6–8.
MODELING: The Exilarch’s conditional direction concerns Dimi’s recognition. Distinguish the outcome of the market decision from an unanswered question alone. -/

def directive (p : Person) (recognized : Prop) (reserved : Prop) := p=«rav-dimi-of-nehardea» ∧ (recognized → reserved)

def recorded (reserved : Prop) (answered : Prop) := ¬answered ∧ ¬reserved

theorem administrativeConsequence (recognized : Prop) (reserved : Prop) (answered : Prop) : directive «rav-dimi-of-nehardea» recognized reserved → recorded reserved answered → ¬recognized := by
  unfold directive recorded at *
  grind

theorem questionAloneInsufficient (answered : Prop) : ¬answered → directive «rav-dimi-of-nehardea» True True ∧ directive «rav-dimi-of-nehardea» False False ∧ ¬answered := by
  unfold directive at *
  grind

end Talmud.MarketQualification
