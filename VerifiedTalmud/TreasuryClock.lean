import VerifiedTalmud.Catalog

namespace Talmud.TreasuryClock
open Catalog
set_option autoImplicit false

def vests (p : Person) (t m : Nat) (g : Prop) := p=«shmuel-(amora)» ∧ (g ∧ t+12≤m)

theorem treasury (t m : Nat) (h : t+12≤m) : vests «shmuel-(amora)» t m True ∧ ¬vests «shmuel-(amora)» t m False := by
  unfold vests at *
  grind

theorem delay (t m k : Nat) (x : vests «shmuel-(amora)» t m True) : (vests «shmuel-(amora)» (t+k) m True ↔ k≤m-(t+12)) := by
  unfold vests at *
  grind

end Talmud.TreasuryClock
