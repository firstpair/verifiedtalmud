import VerifiedTalmud.Catalog

namespace Talmud.TannerySite
open Catalog
set_option autoImplicit false

inductive Direction where | east | south | west | north

def allowed (p : Person) (side : Direction) (distance : Nat) :=
  p = «rabbi-akiva» ∧ side ≠ .west ∧ 50 ≤ distance

theorem excess (s : Direction) (n : Nat) :
    (allowed «rabbi-akiva» s n ∧ ¬(s = .east ∧ 50 ≤ n)) ↔
    (s = .north ∨ s = .south) ∧ 50 ≤ n := by
  cases s <;> simp [allowed] <;> grind

theorem least_move (s : Direction) (n k : Nat) :
    allowed «rabbi-akiva» s (n+k) ↔ s ≠ .west ∧ 50-n ≤ k := by
  simp [allowed]
  omega

end Talmud.TannerySite
