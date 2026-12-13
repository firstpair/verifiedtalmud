import VerifiedTalmud.Catalog

namespace Talmud.CoveringResponsibility
open Catalog

/- SOURCE: Chullin 87a:2–3.
MODELING: Distinguish completed human covering later exposed from wind alone and from the unfulfilled act seen by another. The wind flag describes the reported case, without extending it. -/

def repeatExemption (done : Prop) (exposed : Prop) := done ∧ exposed

def outstanding (done : Prop) (wind : Prop) (witness : Prop) := ¬done ∧ (wind ∨ witness)

theorem distinctHistories (done : Prop) (exposed : Prop) (wind : Prop) (witness : Prop) : repeatExemption done exposed → ¬outstanding done wind witness := by
  unfold repeatExemption outstanding at *
  grind

theorem decisiveEarlierAct (done : Prop) (exposed : Prop) (wind : Prop) (witness : Prop) : exposed → witness → (repeatExemption done exposed ↔ ¬outstanding done wind witness) := by
  unfold repeatExemption outstanding at *
  grind

end Talmud.CoveringResponsibility
