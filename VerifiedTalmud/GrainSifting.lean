import VerifiedTalmud.Catalog

namespace Talmud.GrainSifting
open Catalog

/- SOURCE: Bava Batra 94a:7–8.
MODELING: Use quarter-kav units for impurities in whole se’ah lots. Assume uniform scaling. Model Huna’s full return after sifting rather than deciding between penalty and law. -/

def returned (p : Person) (lots dirt : Nat) := if p=«rav-huna» ∧ lots<dirt then dirt else 0

theorem difference (n d : Nat) (h : n<d) : returned «rav-huna» n d - (d-n) = n := by
  simp [returned,h]; omega

theorem jump (n : Nat) : returned «rav-huna» n (n+1) - returned «rav-huna» n n = n+1 := by
  simp [returned]

end Talmud.GrainSifting
