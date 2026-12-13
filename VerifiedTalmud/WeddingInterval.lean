import VerifiedTalmud.Catalog

namespace Talmud.WeddingInterval
open Catalog
set_option autoImplicit false

def ready (p : Person) (s w : Nat) := p=«shmuel-(amora)» ∧ s+3≤w

theorem earliest (s : Nat) : ¬ready «shmuel-(amora)» s (s+2) ∧ ready «shmuel-(amora)» s (s+3) := by
  unfold ready at *
  grind

theorem shift (s w k : Nat) (a : ready «shmuel-(amora)» s w) : ready «shmuel-(amora)» (s+k) w ↔ k≤w-s-3 := by
  unfold ready at *
  grind

end Talmud.WeddingInterval
