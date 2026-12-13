import VerifiedTalmud.Catalog

namespace Talmud.GestationEvidence
open Catalog
set_option autoImplicit false

def resolved (p : Person) (d : Nat) (f : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (30≤d ∨ f)

theorem early (d : Nat) (f : Prop) : (resolved «rabban-shimon-b-gamliel-(ii)» d f ∧ ¬resolved «rabban-shimon-b-gamliel-(ii)» d False) ↔ d<30 ∧ f := by
  unfold resolved at *
  grind

theorem wait (d k : Nat) (f : Prop) (x : ¬resolved «rabban-shimon-b-gamliel-(ii)» d f) : (resolved «rabban-shimon-b-gamliel-(ii)» (d+k) f ↔ 30-d≤k) ∧ ¬f := by
  unfold resolved at *
  grind

end Talmud.GestationEvidence
