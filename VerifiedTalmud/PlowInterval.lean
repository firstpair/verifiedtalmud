import VerifiedTalmud.Catalog

namespace Talmud.PlowInterval
open Catalog
set_option autoImplicit false

def extension (p : Person) (d b r : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (b≤d ∧ d<r)

theorem contrast (d b r c : Nat) (y : c≤r) : (extension «rabbi-yochanan-b-napacha» d b r ∧ ¬extension «rabbi-yochanan-b-napacha» d c r) ↔ b≤d ∧ d<c := by
  unfold extension at *
  grind

theorem gap (b c r : Nat) (x : b≤c) (y : c≤r) : (r-b)=(r-c)+(c-b) ∧ (extension «rabbi-yochanan-b-napacha» b b r ∧ ¬extension «rabbi-yochanan-b-napacha» b c r ↔ b<c) := by
  unfold extension at *
  grind

end Talmud.PlowInterval
