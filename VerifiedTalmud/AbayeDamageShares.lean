import VerifiedTalmud.Catalog
/-! 46b:9–10. PROPOSAL Abaye’s reading of the cow and offspring. Scale damage to eight parts so the fractions are exact. -/
namespace Talmud.AbayeDamageShares
open Catalog

def allocation (p : Person) (eighth : Nat) :=
  if p = «abaye» then (2*eighth,eighth) else (4*eighth,2*eighth)
def combined (p : Person) (u : Nat) := (allocation p u).1 + (allocation p u).2

theorem ceiling (u : Nat) (h : 0 < u) :
    combined «abaye» u < 4*u ∧ 4*u - combined «abaye» u = (allocation «abaye» u).2 := by
  simp [combined,allocation]; omega

theorem ratio (u : Nat) : (allocation «abaye» u).1 = 2 * (allocation «abaye» u).2 ∧
    2 * combined «abaye» u = 6*u := by simp [combined,allocation]; omega

end Talmud.AbayeDamageShares
