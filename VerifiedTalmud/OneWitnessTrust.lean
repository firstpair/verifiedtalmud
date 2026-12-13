import VerifiedTalmud.Catalog

namespace Talmud.OneWitnessTrust
open Catalog

/- SOURCE: Kiddushin 66a:5–7.
MODELING: Restrict to the silent response and a single witness in Shmuel's account. Ordinary credibility is required for the stronger trust comparison. Compare Abaye's and Rava's readings of that account, not general standards of proof. -/

def ordinary (p : Person) (credible : Prop) (silent : Prop) := p=abaye ∧ silent ∧ credible

def heightened (p : Person) (doubleTrust : Prop) (silent : Prop) := p=rava ∧ silent ∧ doubleTrust

def hierarchy (credible : Prop) (doubleTrust : Prop) := doubleTrust → credible

theorem differenceIdentified (credible : Prop) (doubleTrust : Prop) (silent : Prop) : ordinary abaye credible silent ∧ ¬heightened rava doubleTrust silent ↔ silent ∧ credible ∧ ¬doubleTrust := by
  unfold ordinary heightened at *
  grind

theorem noReversedGap (credible : Prop) (doubleTrust : Prop) (silent : Prop) : silent → ((heightened rava doubleTrust silent → ordinary abaye credible silent) ↔ hierarchy credible doubleTrust) := by
  unfold ordinary heightened hierarchy at *
  grind

end Talmud.OneWitnessTrust
