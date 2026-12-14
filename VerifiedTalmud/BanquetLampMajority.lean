import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 122a:10-11. The bathhouse and lamp cases test the majority intended beneficiary, with an explicit tie rule for the lamp.
MODEL: Model immediate use of light by a strict non-Jewish majority in the gathering. The tie result is not extended to the bathhouse.
-/
namespace Talmud.BanquetLampMajority
open Catalog

def test (n j : Nat) := j<n

theorem criterion (n j d : Nat) (h : test n j) :
    test n (j+d) ↔ d<n-j := by
  simp [test] at * <;> grind

theorem boundary (n j d : Nat) (h : d≤j) :
    test (n+d) (j-d) ↔ j<n+2*d := by
  simp [test] at * <;> grind

end Talmud.BanquetLampMajority
