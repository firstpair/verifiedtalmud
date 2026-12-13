import VerifiedTalmud.Catalog

namespace Talmud.TripleHarvest
open Catalog

/- SOURCE: Bava Batra 36b:5–7.
MODELING: Compare the three-year and three-harvest conditions attributed to Rav and Shmuel. Hold continuous use and the other requirements fixed. In the palm illustration assume three harvests per complete year. -/

def enough (p : Person) (years crops : Nat) :=
  3≤(if p=rav then years else crops)

theorem fast (n : Nat) : (enough «shmuel-(amora)» n (3*n) ∧ ¬enough rav n (3*n)) ↔ n=1 ∨ n=2 := by
  have h : «shmuel-(amora)» ≠ rav := by decide
  simp [enough,h]; omega

theorem slow (y n : Nat) : (enough rav y n ∧ ¬enough «shmuel-(amora)» y n) ↔ 3≤y ∧ n<3 := by
  have h : «shmuel-(amora)» ≠ rav := by decide
  simp [enough,h]

end Talmud.TripleHarvest
