import VerifiedTalmud.Catalog

namespace Talmud.HauranLake
open Catalog
set_option autoImplicit false

def events (p : Person) (i d t : Nat) := p=«rebbi-hanina-from-hauran» ∧ (i>0 ∧ d=1 ∧ t=i+d)

theorem episodes (i d t : Nat) (x : events «rebbi-hanina-from-hauran» i d t) : 2≤t ∧ i=t-1 := by
  unfold events at *
  grind

theorem uncertainty (i d t : Nat) (x : events «rebbi-hanina-from-hauran» i d t) (k : Nat) : events «rebbi-hanina-from-hauran» (i+k) d (t+k) ∧ (t+k=t ↔ k=0) := by
  unfold events at *
  grind

end Talmud.HauranLake
