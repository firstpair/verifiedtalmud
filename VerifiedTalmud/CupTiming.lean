import VerifiedTalmud.Catalog

namespace Talmud.CupTiming
open Catalog
set_option autoImplicit false

def cup (p : Person) (q c b : Nat) := p=«shmuel-(amora)» ∧ (q≤c ∧ c<b)

theorem advance (q c b : Nat) (x : cup «shmuel-(amora)» q c b) : q<b ∧ c-q<b-q := by
  unfold cup at *
  grind

theorem delay (q c b k : Nat) (x : cup «shmuel-(amora)» q c b) : (cup «shmuel-(amora)» q (c+k) b ↔ k<b-c) ∧ (cup «shmuel-(amora)» (q+k) c b ↔ k≤c-q) := by
  unfold cup at *
  grind

end Talmud.CupTiming
