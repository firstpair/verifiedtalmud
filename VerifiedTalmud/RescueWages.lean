import VerifiedTalmud.Catalog

namespace Talmud.RescueWages
open Catalog
set_option autoImplicit false

/-! SOURCE distinguish the two dialogues under an advance agreement.
MODEL the wage and stipulated value separately. -/
def due (p : Person) (saved : Prop) (fee value amount : Nat) :=
  (p = «rav» ∧ saved ∧ amount = value) ∨ (p = «rabi» ∧ ¬saved ∧ amount = fee)

theorem equal_pay (w v : Nat) :
    (∃ a, due «rav» True w v a ∧ due «rabi» False w v a) ↔ w = v := by
  simp [due,eq_comm]

theorem payment_identifies (w v a : Nat) (h : w ≠ v) (p : Person) (s : Prop)
    (k : due p s w v a) : (a = v ↔ s) ∧ (a = w ↔ ¬s) := by
  unfold due at k
  grind

theorem windfall (w v : Nat) (h : 0 < v) :
    ∃ a, due «rav» True w v a ∧ v < v+a := by
  exact ⟨v,Or.inl ⟨rfl,trivial,rfl⟩,by omega⟩

end Talmud.RescueWages
