import VerifiedTalmud.Catalog

namespace Talmud.SparseLeaves
open Catalog

/- SOURCE: Sukkah 4a:6–7.
MODELING: At the minimum sukkah height with leaves already protruding, compare Abaye’s suggested sparse-leaf test and Rava’s rejection for uninhabitability. Divide the area into sunlit and shaded units. -/

def accepted (p : Person) (sun shade : Nat) := p=abaye ∧ shade<sun

theorem difference (s d : Nat) : (accepted abaye s d ∧ ¬accepted rava s d) ↔ 2*d<s+d := by
  have h : rava ≠ abaye := by decide
  simp [accepted,h]; omega

theorem transfer (s d : Nat) : (accepted abaye s d ∧ ¬accepted abaye (s-1) (d+1)) ↔ s=d+1 ∨ s=d+2 := by
  simp [accepted]; omega

end Talmud.SparseLeaves
