import VerifiedTalmud.Catalog

namespace Talmud.DostaiDescent
open Catalog
set_option autoImplicit false

def passes (p : Person) (father mother : Prop) :=
  p = «rabbi-dostai-b-yehuda» ∧ father ∧ mother

theorem asymmetricTest (father mother : Prop) :
    (father ∧ ¬passes «rabbi-dostai-b-yehuda» father mother) ↔
    father ∧ ¬mother := by
  unfold passes
  grind

theorem twoGenerations (a b c : Prop) :
    passes «rabbi-dostai-b-yehuda» c (passes «rabbi-dostai-b-yehuda» a b) ↔
    a ∧ b ∧ c := by
  unfold passes
  grind

end Talmud.DostaiDescent
