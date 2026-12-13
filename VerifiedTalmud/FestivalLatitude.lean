import VerifiedTalmud.Catalog

namespace Talmud.FestivalLatitude
open Catalog
set_option autoImplicit false

def later (d f : Nat) := (1<d ∧ d≤f)

theorem separate (d f : Nat) (x : later d f) : ¬(∀ t, 1≤t → t≤f → t=1) ∧ 1<f := by
  unfold later at *
  grind

theorem last (f : Nat) : (∃ d, later d f) ↔ later f f := by
  unfold later at *
  grind

end Talmud.FestivalLatitude
