import VerifiedTalmud.Catalog

namespace Talmud.ValuationPanel
open Catalog
set_option autoImplicit false

def appraise (p : Person) (l m t : Nat) := p=«rabbi-yaakov-b-acha» ∧ (t=10*l+3*m)

theorem switch (l m t : Nat) (x : appraise «rabbi-yaakov-b-acha» l m t) : appraise «rabbi-yaakov-b-acha» (l+1) m (t+10) ∧ appraise «rabbi-yaakov-b-acha» l (m+1) (t+3) ∧ t+10=t+3+7 := by
  unfold appraise at *
  grind

theorem recover (l m t : Nat) (x : appraise «rabbi-yaakov-b-acha» l m t) : t-3*(l+m)=7*l ∧ (t=3*(l+m) ↔ l=0) := by
  unfold appraise at *
  grind

end Talmud.ValuationPanel
