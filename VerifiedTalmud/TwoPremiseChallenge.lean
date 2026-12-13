import VerifiedTalmud.Catalog

namespace Talmud.TwoPremiseChallenge
open Catalog

/- SOURCE: Ketubot 33a:9–10.
MODELING: Ashi challenges both the relative ordering and the transfer principle. Model only the dependency of this proposed proof of coverage, leaving the underlying classification open. -/

def argument (p : Person) (ordered : Prop) (transfers : Prop) (covered : Prop) := p=«rav-ashi» ∧ (ordered ∧ transfers → covered)

def established (ordered : Prop) (transfers : Prop) := ordered ∧ transfers

theorem locatingFailure (ordered : Prop) (transfers : Prop) (covered : Prop) : argument «rav-ashi» ordered transfers covered → ¬covered → ¬established ordered transfers ∧ (transfers → ¬ordered) := by
  unfold argument established at *
  grind

theorem insufficientReversal (covered : Prop) : covered → argument «rav-ashi» False True covered ∧ argument «rav-ashi» True False covered := by
  unfold argument at *
  grind

end Talmud.TwoPremiseChallenge
