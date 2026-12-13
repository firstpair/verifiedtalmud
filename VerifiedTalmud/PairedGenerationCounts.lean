import VerifiedTalmud.Catalog

namespace Talmud.PairedGenerationCounts
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 9:1:9.
MODELING: Rav Huna's analogy gives three generations in each direction. Count the common starting individual once and use one-based depth on either side. These are positions along one line, not a census. -/

def symmetry (p : Person) (lower : Nat) (upper : Nat) := p=«rav-huna» ∧ lower=3 ∧ upper=lower

theorem sharedStartingPoint (lower : Nat) (upper : Nat) : symmetry «rav-huna» lower upper → lower+upper-1=5 ∧ lower+upper-1>lower := by
  unfold symmetry at *
  grind

theorem noFourthDegreeAsymmetry (lower : Nat) (upper : Nat) (depth : Nat) : symmetry «rav-huna» lower upper → (depth≤lower+1 ∧ depth>upper ↔ depth=4) := by
  unfold symmetry at *
  grind

end Talmud.PairedGenerationCounts
