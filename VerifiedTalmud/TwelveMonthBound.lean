import VerifiedTalmud.Catalog

namespace Talmud.TwelveMonthBound
open Catalog
set_option autoImplicit false

def possible (p : Person) (b s t : Nat) := p=«rav-huna» ∧ b≤s ∧ s≤t ∧ t-b<12

theorem cutoff (b s t : Nat) (a : possible «rav-huna» b s t) : t-s<12 ∧ (b>t-12 ∨ t<12) := by
  unfold possible at a
  omega

theorem last (b s t k : Nat) (a : possible «rav-huna» b s t) : possible «rav-huna» b s (t+k) ↔ k<12-(t-b) := by
  unfold possible at *
  grind

end Talmud.TwelveMonthBound
