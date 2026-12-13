import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 13a:1. Rabbi distinguishes the listed exceptions from other transgressions for Yom Kippur.
MODEL: Count independent cases under the baraita’s own rule, holding atonement conditions otherwise fixed. No theological conclusion beyond the conditional reading.
-/
namespace Talmud.AtonementExceptions
open Catalog

def test (v : Person) (ordinary exceptions repented : Nat) := if v=«rabi» then ordinary+min exceptions repented else 0

theorem residual (a e r : Nat) :
    a+e-test «rabi» a e r=e-r := by
  simp [test] at * <;> omega

theorem increment (a e r : Nat) :
    test «rabi» a e (r+1)>test «rabi» a e r ↔ r<e := by
  simp [test] at * <;> omega

end Talmud.AtonementExceptions
