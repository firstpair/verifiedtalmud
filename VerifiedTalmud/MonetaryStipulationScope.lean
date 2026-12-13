import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 9:1:7. Rav accepts Rabban Shimon ben Gamliel’s inheritance result without adopting a blanket objection to contrary stipulations.
MODEL: Compare invalidity by the stated textual objection only, separating monetary from personal terms.
-/
namespace Talmud.MonetaryStipulationScope
open Catalog

def test (v : Person) (c m : Prop) := v=«rav» ∧ c ∧ ¬m ∨ v=«rabban-shimon-b-gamliel-(ii)» ∧ c

theorem criterion (c m : Prop) :
    test «rabban-shimon-b-gamliel-(ii)» c m ∧ ¬test «rav» c m ↔ c ∧ m := by
  simp [test,«rav»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

theorem boundary (c : Prop) :
    (test «rav» c True ↔ test «rabban-shimon-b-gamliel-(ii)» c True) ∧ (test «rav» c False ↔ test «rabban-shimon-b-gamliel-(ii)» c False) ↔ ¬c := by
  simp [test,«rav»,«rabban-shimon-b-gamliel-(ii)»] at * <;> grind

end Talmud.MonetaryStipulationScope
