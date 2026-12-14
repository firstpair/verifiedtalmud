import VerifiedTalmud.Catalog

namespace Talmud.SilenceAndReputation
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 9:9:3.
MODELING: Distinguish Bar Kappara's praise of silence for both classes from the proverb’s attribution of perceived wisdom. Include the stated extension to the wise. -/

def advice (p : Person) (wise : Prop) (silent : Prop) (becoming : Prop) := p=«bar-kappara» ∧ (silent → wise → becoming) ∧ (silent → ¬wise → becoming)

def proverb (p : Person) (wise : Prop) (silent : Prop) (regarded : Prop) := p=«king-solomon» ∧ (silent → ¬wise → regarded) ∧ (silent → wise → regarded)

theorem jointConsequence (wise : Prop) (silent : Prop) (regarded : Prop) (becoming : Prop) : advice «bar-kappara» wise silent becoming → proverb «king-solomon» wise silent regarded → silent → becoming ∧ regarded := by
  unfold advice proverb at *
  grind

theorem reputationIsInsufficient  : proverb «king-solomon» True True True ∧ proverb «king-solomon» False True True := by
  unfold proverb at *
  grind

end Talmud.SilenceAndReputation
