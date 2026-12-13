import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 48b:10-11. At half coverage the Gemara tests whether Rabban Shimon ben Gamliel protects just the secured part while Rabbi protects nothing.
MODEL: Reconstruct that provisional reading only. Compare a fully covered loan with the half-covered example.
-/
namespace Talmud.CollateralReadings
open Catalog

def test (v : Person) (debt pledge : Nat) := if debt≤pledge then debt else if v=«rabban-shimon-b-gamliel-(ii)» then pledge else 0

theorem half (n : Nat) (h : 0<n) :
    test «rabban-shimon-b-gamliel-(ii)» (2*n) n-test «rabi» (2*n) n=n := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabi»] at * <;> grind

theorem topup (n x : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» (2*n) (n+x)=test «rabi» (2*n) (n+x) ↔ n≤x := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabi»] at * <;> grind

end Talmud.CollateralReadings
