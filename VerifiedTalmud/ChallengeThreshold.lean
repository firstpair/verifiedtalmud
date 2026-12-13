import VerifiedTalmud.Catalog

namespace Talmud.ChallengeThreshold
open Catalog
set_option autoImplicit false

def minimum (p : Person) (n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ 2≤n

theorem complete (n k : Nat) : minimum «rabbi-yochanan-b-napacha» (n+k) ↔ 2-n≤k := by
  unfold minimum at *
  grind

theorem rumor (n : Nat) (x : ¬minimum «rabbi-yochanan-b-napacha» n) : minimum «rabbi-yochanan-b-napacha» (n+1) ↔ n=1 := by
  unfold minimum at *
  grind

end Talmud.ChallengeThreshold
