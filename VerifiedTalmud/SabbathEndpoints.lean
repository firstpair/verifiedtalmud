import VerifiedTalmud.Catalog

namespace Talmud.SabbathEndpoints
open Catalog
set_option autoImplicit false

def order (p : Person) (o f c : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (o<f ∧ f<c)

theorem slots (o f c : Nat) (x : order «rabbi-yehoshua-b-levi» o f c) : c≥o+2 ∧ (c=o+2 ↔ f=o+1 ∧ c=f+1) := by
  unfold order at *
  grind

theorem uniqueSlot (o f c g : Nat) (h : order «rabbi-yehoshua-b-levi» o f c) (k : order «rabbi-yehoshua-b-levi» o g c) (l : c≤o+2) : f=g ∧ g+1=c := by
  unfold order at *
  grind

end Talmud.SabbathEndpoints
