import VerifiedTalmud.Catalog

namespace Talmud.GiftTimes
open Catalog
set_option autoImplicit false

/- Gift is expressly linked to the contemplated or completed loan.
   Times encode order, not a statutory duration. -/
def outside (p : Person) (loan repayment gift : Nat) :=
  p = «rabban-gamliel» ∧ (gift<loan ∨ repayment<gift)

theorem exhaustive (a b t : Nat) :
    ¬outside «rabban-gamliel» a b t ↔ a ≤ t ∧ t ≤ b := by
  simp [outside]

theorem stable (a b t : Nat) :
    (∀ k, outside «rabban-gamliel» a (b+k) t) ↔ t<a := by
  constructor
  · intro h
    have x := h t
    simp [outside] at x
    omega
  · intro h k; exact ⟨rfl,.inl h⟩

end Talmud.GiftTimes
