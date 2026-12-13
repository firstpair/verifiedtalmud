import VerifiedTalmud.Catalog

namespace Talmud.SpoiledShape
open Catalog
set_option autoImplicit false

/-! DISPUTE two classifications in the cited analogy, not a
biological model. The predicates stand for ritual decisions only. -/
def answer (p : Person) (birth : Prop) :=
  (p = «rabbi-yochanan-b-napacha» ∧ birth) ∨ (p = «rabbi-shimon-b-lakish» ∧ ¬birth)

theorem analogy (b comparison : Prop) (k : ¬comparison)
    (h : answer «rabbi-yochanan-b-napacha» b) : ¬(b ↔ comparison) := by
  have : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold answer at h
  grind

theorem force_of_transfer (b comparison : Prop) (k : ¬comparison) :
    (b ↔ comparison) ↔ answer «rabbi-shimon-b-lakish» b := by
  simp [answer,k,show «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» by decide]

theorem no_uniform_rule :
    ¬∃ b, answer «rabbi-yochanan-b-napacha» b ∧ answer «rabbi-shimon-b-lakish» b := by
  have : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold answer
  grind

end Talmud.SpoiledShape
