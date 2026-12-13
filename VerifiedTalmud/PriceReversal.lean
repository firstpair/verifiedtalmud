import VerifiedTalmud.Catalog

namespace Talmud.PriceReversal
open Catalog
set_option autoImplicit false

def reversal (p : Person) (l c h : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (l+1=c ∧ c+1=h)

theorem equalLoss (l c h : Nat) (x : reversal «rabbi-yochanan-b-napacha» l c h) : c-l=h-c ∧ l+h=2*c := by
  unfold reversal at *
  grind

theorem correction (l c h k : Nat) (x : reversal «rabbi-yochanan-b-napacha» l c h) (y : l+k=c) : c+k=h ∧ h-l=2*k ∧ k=1 := by
  unfold reversal at *
  grind

end Talmud.PriceReversal
