import VerifiedTalmud.Catalog
/-! 40b:7–8. REFUTATION Minimum joint counts for the two species in Rav Huna and the cited baraita. -/
namespace Talmud.TailJointObjection
open Catalog

inductive Animal where | kid | lamb
def minimum (speaker : Option Person) (a : Animal) : Nat :=
  (match a with | .kid => 2 | .lamb => 3) + (if speaker = some «rav-huna» then 1 else 0)

theorem exactObjection (a : Animal) (j : Nat) :
    (j ≥ minimum none a ∧ j < minimum (some «rav-huna») a) ↔ j = minimum none a := by
  cases a <;> simp [minimum] <;> omega

theorem relocation : minimum (some «rav-huna») .kid = minimum none .lamb ∧
    minimum none .kid < minimum (some «rav-huna») .kid := by decide

end Talmud.TailJointObjection
