import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 10b:13-14. The discussion interprets restitution as completing compensation because the owner retains the carcass.
MODEL: Assume prior value v, recoverable salvage s and payment p in a common unit without later depreciation.
-/
namespace Talmud.SalvageCompletesLoss
open Catalog

def test (v s p : Nat) := s+p=v

theorem criterion (v s p : Nat) (q : test v s p) :
    p=v-s ∧ (p=v ↔ s=0) := by
  simp [test] at * <;> grind

theorem boundary (v s p k : Nat) (q : test v s p) (h : k≤p) :
    test v (s+k) (p-k) ∧ (test v (s+k) p ↔ k=0) := by
  simp [test] at * <;> grind

end Talmud.SalvageCompletesLoss
