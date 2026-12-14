import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 97a:5-8. Rav Sheshet infers the need to retain assets for collecting the marriage contract.
MODEL: Use a fixed available estate with exact valuations and no separate assets. Require preservation of the claim after maintenance sales.
-/
namespace Talmud.WidowMaintenanceReserve
open Catalog

def test (v : Person) (e s c : Nat) := v=«rav-sheshet» ∧ (s+c≤e)

theorem criterion (e s c x : Nat) (q : test «rav-sheshet» e s c) :
    test «rav-sheshet» e (s+x) c ↔ x≤e-s-c := by
  simp [test] at * <;> grind

theorem boundary (e s c : Nat) :
    test «rav-sheshet» e s c ∧ ¬test «rav-sheshet» e (s+1) c ↔ s+c=e := by
  simp [test] at * <;> grind

end Talmud.WidowMaintenanceReserve
