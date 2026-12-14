import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 1:2:3. Rabban Shimon ben Gamliel gives four handbreadths for beam exemption while Rav’s report exempts below four cubits from everything.
MODEL: Compare stated sufficient conditions only. Let a cubit contain an integral number greater than one of handbreadths. Failure to qualify does not itself impose a beam.
-/
namespace Talmud.AlleyMeasureUnits
open Catalog

def test (v : Person) (d c : Nat) := 1<c ∧ (v=«rabban-shimon-b-gamliel-(ii)» ∧ d<4 ∨ v=«rav» ∧ d<4*c)

theorem criterion (d c : Nat) (h : 1<c) :
    test «rav» d c ∧ ¬test «rabban-shimon-b-gamliel-(ii)» d c ↔ 4≤d ∧ d<4*c := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rav»] at * <;> grind

theorem boundary (d c : Nat) (h : test «rabban-shimon-b-gamliel-(ii)» d c) :
    test «rav» (d+4*(c-1)) c ∧ ¬test «rav» (d+4*c) c := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rav»] at * <;> grind

end Talmud.AlleyMeasureUnits
