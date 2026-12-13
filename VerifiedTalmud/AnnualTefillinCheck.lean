import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 10:1:8. Rabbi requires inspection every twelve months. Rabban Shimon ben Gamliel does not require periodic checks.
MODEL: Count completed anniversaries since the last check, without other grounds for inspection.
-/
namespace Talmud.AnnualTefillinCheck
open Catalog

def test (v : Person) (elapsed checks : Nat) := v=«rabi» ∧ elapsed<12*(checks+1) ∨ v=«rabban-shimon-b-gamliel-(ii)»

theorem criterion (e c : Nat) :
    test «rabban-shimon-b-gamliel-(ii)» e c ∧ ¬test «rabi» e c ↔ 12*(c+1)≤e := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (e c : Nat) :
    test «rabi» (e+12) (c+1) ↔ test «rabi» e c := by
  simp [test,«rabi»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.AnnualTefillinCheck
