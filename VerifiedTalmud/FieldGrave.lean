import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 25b:15. Rabbi accepts the found grave as the missing one. Rabban Shimon ben Gamliel requires a full search.
MODEL: After one grave is found, vary only the remaining unchecked area, assuming no additional finds.
-/
namespace Talmud.FieldGrave
open Catalog

def test (v : Person) (size checked : Nat) := checked≤size ∧ (v=«rabi» ∨ size≤checked)

theorem gap (s c : Nat) :
    (test «rabi» s c ∧ ¬test «rabban-shimon-b-gamliel-(ii)» s c) ↔ 0<s-c := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> omega

theorem finish (s c k : Nat) (h : test «rabi» s c) :
    test «rabban-shimon-b-gamliel-(ii)» s (c+k) ↔ k=s-c := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> omega

end Talmud.FieldGrave
