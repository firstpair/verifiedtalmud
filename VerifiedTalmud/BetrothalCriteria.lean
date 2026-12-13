import VerifiedTalmud.Catalog

namespace Talmud.BetrothalCriteria
open Catalog
set_option autoImplicit false

def fit (p : Person) (e k : Prop) := p=«shimon-hatimni» ∧ e ∨ p=«rabbi-shimon-b-menasya» ∧ k

theorem distinguish (e k : Prop) : fit «shimon-hatimni» e k ∧ ¬fit «rabbi-shimon-b-menasya» e k ↔ e ∧ ¬k := by
  have distinct : «shimon-hatimni» ≠ «rabbi-shimon-b-menasya» := by decide
  unfold fit at *
  grind

theorem order (e k : Prop) (a : k → e) (h : fit «rabbi-shimon-b-menasya» e k) : fit «shimon-hatimni» e k ∧ e := by
  have distinct : «shimon-hatimni» ≠ «rabbi-shimon-b-menasya» := by decide
  unfold fit at *
  grind

end Talmud.BetrothalCriteria
