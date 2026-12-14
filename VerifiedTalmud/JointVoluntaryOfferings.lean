import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 5a:6. Rav Adda son of Rav Yitzhak invokes a distinction between joint bird and meal offerings.
MODEL: Restrict donor groups to one or two. Compare minimum separate offerings for a pair of donors.
-/
namespace Talmud.JointVoluntaryOfferings
open Catalog

def test (b : Prop) (s p n k : Nat) := s+2*p=n ∧ s+p=k ∧ (b ∨ p=0)

theorem criterion (s p n k : Nat) (q : test True s p n k) :
    2*k≥n ∧ (k=n ↔ p=0) := by
  simp [test] at * <;> grind

theorem boundary (s p n k : Nat) (q : test True s p n k) :
    test False n 0 n (k+p) ∧ (test False n 0 n k ↔ p=0) := by
  simp [test] at * <;> grind

end Talmud.JointVoluntaryOfferings
