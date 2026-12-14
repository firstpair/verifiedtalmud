import VerifiedTalmud.Catalog

namespace Talmud.PooledRemainders
open Catalog

/- SOURCE: Menachot 104a:4–9.
MODELING: Apply the unfixed alternative in the response to Abaye's collection-horn challenge. Each five-log contribution leaves one log after four. Test pooling all remainders as one pledge. -/

def pledge (donors : Nat) := donors=3 ∨ donors=4 ∨ 6≤donors

theorem poolingThreshold (donors : Nat) : donors≤5 → (pledge (donors*5-donors*4) ↔ donors=3 ∨ donors=4) := by
  unfold pledge at *
  grind

theorem eventualPermanence (donors : Nat) : (∀ n : Nat, donors≤n → pledge (n*5-n*4)) ↔ 6≤donors := by
  unfold pledge
  constructor
  · intro h; by_cases g : donors≤5
    · have k := h 5 g; omega
    · omega
  · omega

end Talmud.PooledRemainders
