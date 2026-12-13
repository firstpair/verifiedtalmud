import VerifiedTalmud.Catalog

namespace Talmud.BorrowedDough
open Catalog
set_option autoImplicit false

def reach (p : Person) (own lender waterOnly : Prop) :=
  own ∧ (lender ∨ p = «rabbi-yehudah-b-ilai» ∧ waterOnly)

theorem extra (a b w : Prop) :
    reach «rabbi-yehudah-b-ilai» a b w ∧ ¬(a ∧ b) ↔ a ∧ ¬b ∧ w := by
  unfold reach
  grind

theorem same_range (a b : Nat → Prop) :
    (∀ x, reach «rabbi-yehudah-b-ilai» (a x) (b x) True ↔ a x ∧ b x) ↔
      (∀ x, a x → b x) := by
  simp [reach]

end Talmud.BorrowedDough
