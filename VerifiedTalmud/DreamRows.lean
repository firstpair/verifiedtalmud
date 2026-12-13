import VerifiedTalmud.Catalog

namespace Talmud.DreamRows
open Catalog
set_option autoImplicit false

def count (p : Person) (s x : Nat) := p=«rabbi-yose-b-chalafta» ∧ (x=s+10)

theorem offset (s x : Nat) (x0 : count «rabbi-yose-b-chalafta» s x) : x<s+20 ∧ x+10=s+20 := by
  unfold count at *
  grind

theorem reconcile (s t x : Nat) (h : count «rabbi-yose-b-chalafta» s x) : (x=t+20 ↔ s=t+10) := by
  unfold count at *
  grind

end Talmud.DreamRows
