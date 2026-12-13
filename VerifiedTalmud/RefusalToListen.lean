import VerifiedTalmud.Catalog

namespace Talmud.RefusalToListen
open Catalog

/- SOURCE: Shabbat 55a:4.
MODELING: Within Zeira’s exchange compare the proposed excuse of anticipated rejection with the direction to rebuke nevertheless. No claim beyond the specific occasion. -/

def excuse (occasion : Prop) (acceptance : Prop) := occasion ∧ acceptance

def insistence (p : Person) (occasion : Prop) := p=«rav-zera» ∧ occasion

theorem additionalDemand (occasion : Prop) (acceptance : Prop) : insistence «rav-zera» occasion ∧ ¬excuse occasion acceptance ↔ occasion ∧ ¬acceptance := by
  unfold excuse insistence at *
  grind

theorem agreementCriterion (occasion : Prop) (acceptance : Prop) : (insistence «rav-zera» occasion ↔ excuse occasion acceptance) ↔ (occasion → acceptance) := by
  unfold excuse insistence at *
  grind

end Talmud.RefusalToListen
