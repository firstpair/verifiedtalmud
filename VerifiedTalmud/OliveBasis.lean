import VerifiedTalmud.Catalog

namespace Talmud.OliveBasis
open Catalog
set_option autoImplicit false

def pickled (p : Person) (t b n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (t=b+n)

theorem basis (t b n : Nat) (x : pickled «rabbi-yochanan-b-napacha» t b n) : t-n=b ∧ (t=b ↔ n=0) := by
  unfold pickled at *
  grind

theorem invariant (t b n k : Nat) (x : pickled «rabbi-yochanan-b-napacha» t b n) : pickled «rabbi-yochanan-b-napacha» (t+k) b (n+k) ∧ (k>0 → ¬pickled «rabbi-yochanan-b-napacha» (t+k) b n) := by
  unfold pickled at *
  grind

end Talmud.OliveBasis
