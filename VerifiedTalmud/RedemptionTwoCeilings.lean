import VerifiedTalmud.Catalog

namespace Talmud.RedemptionTwoCeilings
open Catalog
set_option autoImplicit false

def within (p : Person) (v k r : Nat) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (r≤v ∧ r≤k)

theorem joint (v k r : Nat) : (within «rabban-shimon-b-gamliel-(ii)» v k r ↔ r≤min v k) ∧ (within «rabban-shimon-b-gamliel-(ii)» v k r → within «rabban-shimon-b-gamliel-(ii)» k v r) := by
  unfold within at *
  grind

theorem contract (v k r : Nat) (h : r≤v) (l : ¬within «rabban-shimon-b-gamliel-(ii)» v k r) : k<v ∧ v-r<v-k := by
  unfold within at *
  grind

end Talmud.RedemptionTwoCeilings
