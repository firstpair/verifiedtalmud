import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 79a:15-18. Zeiri ties sanctification to slaughter. The reply distinguishes a later defect from one at slaughter.
MODEL: Assume the service vessel and test the compatible order of consecutive events, with another offering available before night.
-/
namespace Talmud.LibationTimingResponse
open Catalog

def test (v : Person) (s d r n : Nat) := v=«zeiri» ∧ (s<d ∧ d≤r ∧ r<n)

theorem criterion (s d r n : Nat) (h : test «zeiri» s d r n) :
    s+2≤n ∧ ¬test «zeiri» s s r n := by
  simp [test] at * <;> grind

theorem boundary (s d r n : Nat) (h : test «zeiri» s d r n) :
    n=s+2 ↔ d=s+1 ∧ r=d ∧ n=r+1 := by
  simp [test] at * <;> grind

end Talmud.LibationTimingResponse
