import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 61b:5. The argument from a mesura extends to measures as small as a quarter-log.
MODEL: Include both thirty and thirty-three as denominator readings given the parenthesis. Express strict comparison of k quarter-logs to one mesura by clearing denominators.
-/
namespace Talmud.MesuraVariantBound
open Catalog

def test (d k : Nat) := 4<d*k

theorem criterion (d k : Nat) (h : 30≤d) :
    test d k ↔ 0<k := by
  unfold test
  constructor
  · intro a
    by_cases e : 0<k
    · exact e
    have h0 : k=0 := by omega
    simp [h0] at a
  · intro a
    have u := Nat.mul_le_mul h (show 1≤k from a)
    omega

theorem boundary (d : Nat) (h : 30≤d) (q : d≤33) :
    7*4<d ∧ d<9*4 ∧ (8*4<d ↔ d=33) := by
  omega

end Talmud.MesuraVariantBound
