import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 109b:1. The orphan applies the one-day and two-day herding burdens to the distribution of hides.
MODEL: For n one-ox owners and m nonowners use one hide per ox in the stated group. Test whether additional supply s can satisfy the proposed claims, without asserting such a supply exists.
-/
namespace Talmud.SodomHideDistribution
open Catalog

def test (n m s : Nat) := n+2*m≤n+s

theorem criterion (n m s : Nat) :
    (test n m s ↔ 2*m≤s) ∧ (test n m 0 ↔ m=0) := by
  simp [test] at * <;> omega

theorem boundary (n m s k : Nat) (h : test n m s) :
    test n (m+k) s ↔ 2*k≤s-2*m := by
  simp [test] at * <;> omega

end Talmud.SodomHideDistribution
