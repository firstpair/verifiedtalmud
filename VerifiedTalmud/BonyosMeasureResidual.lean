import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 83a:6-10. The measure Bonyos sends to Rabbi is compared with three reported seah sizes.
MODEL: Use the displayed integral egg counts 144, 173 and 207 to test candidate additions reaching 217. The proposed hallah adjustment is a question of fit, not a final calibration.
-/
namespace Talmud.BonyosMeasureResidual
open Catalog

def test (v w : Person) (x a : Nat) := v=«bonyos» ∧ w=«rabi» ∧ ((x=144 ∨ x=173 ∨ x=207) ∧ x+a=217)

theorem criterion (x a : Nat) (q : test «bonyos» «rabi» x a) :
    10≤a ∧ (a=10 ↔ x=207) := by
  simp [test,«bonyos»,«rabi»] at * <;> omega

theorem boundary (x a : Nat) (q : test «bonyos» «rabi» x a) (h : x≠207) :
    44≤a ∧ (a=44 ∨ a=73) := by
  simp [test,«bonyos»,«rabi»] at * <;> omega

end Talmud.BonyosMeasureResidual
