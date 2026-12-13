import VerifiedTalmud.Catalog
/-! 2:5:3. Two crop reports about David. Compare Samuel bar Nahman’s allocation with that of the sages, abstracting from ownership. -/
namespace Talmud.DavidPlots
open Catalog

def harmonize (t : Option Person) (fields years : Nat) :=
  if t = some «rabbi-shmuel-b-nahmani» then fields = 2 ∧ years = 1 else fields = 1 ∧ years = 2

theorem transpose (f y : Nat) : harmonize (some «rabbi-shmuel-b-nahmani») f y ↔ harmonize none y f := by
  simp [harmonize,and_comm]

theorem possibilities (f y : Nat) : harmonize (some «rabbi-shmuel-b-nahmani») f y ∨ harmonize none f y ↔
    f > 0 ∧ y > 0 ∧ f + y = 3 := by
  simp [harmonize]
  omega

end Talmud.DavidPlots
