import VerifiedTalmud.Catalog

namespace Talmud.EntryOrder
open Catalog
set_option autoImplicit false

def order (p : Person) (k a h : Nat) := p=«rabbi-yose-b-chalafta» ∧ k<a ∧ a<h

theorem separation (k a h : Nat) (x : order «rabbi-yose-b-chalafta» k a h) : k+2≤h ∧ (h-k=2 ↔ a=k+1 ∧ h=a+1) := by
  unfold order at *
  grind

theorem unique (k a h : Nat) (x : order «rabbi-yose-b-chalafta» k a h) (b : 1≤k) (c : h≤3) : k=1 ∧ a=2 ∧ h=3 := by
  unfold order at *
  grind

end Talmud.EntryOrder
