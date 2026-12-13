import VerifiedTalmud.Catalog

namespace Talmud.PropheticSupport
open Catalog
set_option autoImplicit false

def sequence (p : Person) (k t e : Nat) := p=«ezekiel» ∧ (k≤t ∧ t<e)

theorem earlier (k t e : Nat) (x : sequence «ezekiel» k t e) : k<e ∧ ¬(e≤k) := by
  unfold sequence at *
  grind

theorem precedent (k t u e : Nat) (x : sequence «ezekiel» k t e) (y : sequence «ezekiel» u t e) : k<e ∧ u<e ∧ ¬ sequence «ezekiel» e t e := by
  unfold sequence at *
  grind

end Talmud.PropheticSupport
