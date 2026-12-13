import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 3a:3-5. Rabbi identifies the two textual rams. The Gemara also defends the comparison by counting only obligations of the day if two animals are required.
MODEL: Hold the bull condition fixed. The second reading separates one additional offering. Compare with two day obligations at Shavuot.
-/
namespace Talmud.InauguralComparison
open Catalog

def test (v : Person) (separate : Bool) (total extra : Nat) := (v=«rabi» ∧ separate=false ∧ total=1 ∧ extra=0) ∨ (separate=true ∧ total=2 ∧ extra=1)

theorem invariant (s : Bool) (n k : Nat) (h : test «rabi» s n k) :
    n-k=1 ∧ n-k≠2 := by
  simp [test] at * <;> omega

theorem misleading (s : Bool) (n k : Nat) (h : test «rabi» s n k) :
    n=2 ↔ k=1 := by
  simp [test] at * <;> omega

end Talmud.InauguralComparison
