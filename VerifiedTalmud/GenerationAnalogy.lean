import VerifiedTalmud.Catalog

namespace Talmud.GenerationAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 11:1:6.
MODELING: Use the three-generation parallel in Huna's reading. Count one common reference generation when combining upward and downward chains. Distinguish union size from the two separate lengths. -/

def analogy (lower : Nat) (upper : Nat) := lower=3 ∧ upper=lower

def unionCount (lower : Nat) (upper : Nat) (overlap : Nat) (total : Nat) := overlap≤lower ∧ total+overlap=lower+upper

theorem combinedReach (lower : Nat) (upper : Nat) (overlap : Nat) (total : Nat) : analogy lower upper → unionCount lower upper overlap total → overlap=1 → total=5 := by
  unfold analogy unionCount at *
  grind

theorem reverseInference (lower : Nat) (upper : Nat) (overlap : Nat) (total : Nat) : analogy lower upper → unionCount lower upper overlap total → (total<5 ↔ 1<overlap) := by
  unfold analogy unionCount at *
  grind

end Talmud.GenerationAnalogy
