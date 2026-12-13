import VerifiedTalmud.Catalog

namespace Talmud.SharedCourtyard
open Catalog

/- SOURCE: Nedarim 88b:5–6.
MODELING: Ashi reconciles the exclusion of the wife with acquisition for others by her own courtyard in the alley. Compare this explanation with a blanket exclusion. -/

def sharedCourtyard (p : Person) (courtyard : Prop) (own : Prop) (others : Prop) := p=«rav-ashi» ∧ ((courtyard → own) ∧ (own → others))

theorem criterion (courtyard : Prop) (own : Prop) (others : Prop) (h : sharedCourtyard «rav-ashi» courtyard own others) (c : courtyard) : others := by
  unfold sharedCourtyard at *
  grind

theorem consequence (courtyard : Prop) (own : Prop) : sharedCourtyard «rav-ashi» courtyard own False ↔ ¬courtyard ∧ ¬own := by
  unfold sharedCourtyard at *
  grind

end Talmud.SharedCourtyard
