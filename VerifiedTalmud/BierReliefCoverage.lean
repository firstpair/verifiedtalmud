import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 7:1:5. The ordinary stopping point includes the carriers and two successive replacement teams.
MODEL: Assume each team requires the same positive number n and persons do not overlap. Hold need, recognition and special honor exceptions absent. Test whether a arrivals suffice.
-/
namespace Talmud.BierReliefCoverage
open Catalog

def test (n a : Nat) := 0<n ∧ n+n+n≤a

theorem criterion (n a : Nat) (h : 0<n) :
    test n a ↔ n≤a/3 := by
  simp [test] at * <;> omega

theorem boundary (n a k : Nat) (h : test n a) :
    test (n+k) a ↔ 3*k≤a-3*n := by
  simp [test] at * <;> omega

end Talmud.BierReliefCoverage
