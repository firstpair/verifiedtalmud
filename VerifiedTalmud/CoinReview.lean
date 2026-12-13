import VerifiedTalmud.Catalog

namespace Talmud.CoinReview
open Catalog
set_option autoImplicit false

/-! One bad coin, actual reliance and loss as in the narrative.
A replacement is valued here at the entire loss. -/
def mustPay (qualified : Person → Prop) (p : Person) (loss : Nat) :=
  0 < loss ∧ ¬ qualified p
def settled (qualified : Person → Prop) (p : Person) (loss paid : Nat) :=
  paid ≤ loss ∧ (mustPay qualified p loss → paid = loss)

theorem beyond_duty (q : Person → Prop) (loss paid : Nat) (h : 0 < paid)
    (k : settled q «rabbi-chiyya» loss paid) :
    ¬ mustPay q «rabbi-chiyya» loss ↔ q «rabbi-chiyya» := by
  unfold mustPay
  have := Nat.lt_of_lt_of_le h k.1
  grind

theorem incomplete_implies_expertise (q : Person → Prop) (p : Person) (l r : Nat)
    (h : r < l) : settled q p l r ↔ q p := by
  unfold settled mustPay
  grind

theorem payment_ambiguous (p : Person) (l : Nat) (h : 0 < l) :
    ∃ q r, settled q p l l ∧ settled r p l l ∧ mustPay q p l ∧ ¬ mustPay r p l :=
  ⟨fun _ => False, fun _ => True, by simp [settled,mustPay,h]⟩

theorem all_amounts (q : Person → Prop) (l : Nat) (h : 0 < l) :
    (∀ r, r ≤ l → settled q «rabbi-chiyya» l r) ↔ q «rabbi-chiyya» := by
  constructor
  · intro a
    exact (incomplete_implies_expertise _ _ _ _ h).mp (a 0 (Nat.zero_le _))
  · intro a r hr
    exact ⟨hr,fun m => False.elim (m.2 a)⟩

end Talmud.CoinReview
