import VerifiedTalmud.Catalog

namespace Talmud.OneCupDusk
open Catalog
set_option autoImplicit false

def order (p : Person) (g l s h : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (g<l ∧ g<s ∧ l<h ∧ s<h ∧ l≠s)

theorem exchange (g l s h : Nat) (x : order «rabbi-yehudah-b-ilai» g l s h) : order «rabbi-yehudah-b-ilai» g s l h ∧ g+3≤h := by
  unfold order at *
  grind

theorem tight (g l s h : Nat) (x : order «rabbi-yehudah-b-ilai» g l s h) (y : h=g+3) : l+s=g+h ∧ (l=g+1 ↔ s=g+2) := by
  unfold order at *
  grind

end Talmud.OneCupDusk
