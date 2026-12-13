import VerifiedTalmud.Catalog

namespace Talmud.InvestorHead
open Catalog
set_option autoImplicit false

/- Compare the head and tail components in doubled value units,
   keeping ordinary profit sharing and capital recovery separate. -/
def change (owner : Person) (head tail beforeValue afterValue : Nat) :=
  owner = «rabbi-elazar-of-hagronya» ∧ beforeValue = 2*head ∧ afterValue = head+tail

theorem comparison (h t a b : Nat) (deal : change «rabbi-elazar-of-hagronya» h t a b) :
    (a < b ↔ h < t) ∧ (a = b ↔ h = t) ∧ (b < a ↔ t < h) := by
  unfold change at deal
  omega

theorem not_automatic :
    ∀ t, ∃ h a b, change «rabbi-elazar-of-hagronya» h t a b ∧ b < a := by
  intro t
  exact ⟨t+1,2*(t+1),t+1+t,⟨rfl,rfl,rfl⟩,by omega⟩

theorem sensitivity (h t k a b a' b' : Nat)
    (x : change «rabbi-elazar-of-hagronya» h t a b)
    (y : change «rabbi-elazar-of-hagronya» (h+k) (t+k) a' b') :
    a'+b = a+b' := by
  unfold change at x y
  omega

end Talmud.InvestorHead
