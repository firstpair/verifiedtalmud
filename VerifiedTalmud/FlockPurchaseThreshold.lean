import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 118b:20-21. The reconciliation distinguishes three robust sheep from three lean ones.
MODEL: Restrict to the numbers two through five. Use the supplied interpretation of the two threshold readings.
-/
namespace Talmud.FlockPurchaseThreshold
open Catalog

def test (r : Prop) (n : Nat) := n≤5 ∧ (4≤n ∨ r ∧ 3≤n)

theorem criterion (n : Nat) :
    test True n ∧ ¬test False n ↔ n=3 := by
  simp [test] at * <;> grind

theorem boundary (n : Nat) :
    test True n ∧ test False (n+1) ↔ n=3 ∨ n=4 := by
  simp [test] at * <;> grind

end Talmud.FlockPurchaseThreshold
