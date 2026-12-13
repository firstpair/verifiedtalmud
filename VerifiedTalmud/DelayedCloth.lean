import VerifiedTalmud.Catalog

namespace Talmud.DelayedCloth
open Catalog

/- SOURCE: Nedarim 48b:4.
MODELING: Ashi contrasts immediate cloth acquisition and a future property acquisition conditioned on a descendant becoming a scholar. Compare dates assuming the condition eventually occurs. -/

def delayedCloth (p : Person) (grantDay : Nat) (returned : Nat) (scholar : Nat) := p=«rav-ashi» ∧ (grantDay≤returned ∧ returned<scholar)

theorem criterion (grantDay : Nat) (returned : Nat) (scholar : Nat) (h : delayedCloth «rav-ashi» grantDay returned scholar) : grantDay<scholar := by
  unfold delayedCloth at *
  grind

theorem consequence (grantDay : Nat) (scholar : Nat) : delayedCloth «rav-ashi» grantDay (scholar-1) scholar ↔ grantDay<scholar := by
  unfold delayedCloth at *
  grind

end Talmud.DelayedCloth
