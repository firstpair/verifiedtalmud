import VerifiedTalmud.Catalog

namespace Talmud.DelayedHearing
open Catalog

/- SOURCE: Nedarim 72b:3–5.
MODELING: Rava tests whether an advance declaration proves annulment without hearing. Model the reply that its effect awaits hearing. -/

def delayedHearing (p : Person) (declared : Prop) (heard : Prop) (effective : Prop) := p=rava ∧ ((effective ↔ declared ∧ heard))

theorem criterion (declared : Prop) (heard : Prop) (effective : Prop) (h : delayedHearing rava declared heard effective) (e : effective) : heard := by
  unfold delayedHearing at *
  grind

theorem consequence (declared : Prop) (heard : Prop) (h : ¬heard) : delayedHearing rava declared heard False ∧ delayedHearing rava (¬declared) heard False := by
  unfold delayedHearing at *
  grind

end Talmud.DelayedHearing
