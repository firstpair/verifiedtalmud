import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 7b:10. Rabban Shimon ben Gamliel limits suitability to adjacent courtyards while the Sages raise occasional overflow.
MODEL: Model the objection by counting potential spillover as a separate ground for exposure.
-/
namespace Talmud.GatehouseOverflow
open Catalog

def test (v : Person) (a s o : Prop) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (a ∨ (s ∧ o))

theorem criterion (a o : Prop) :
    test «rabban-shimon-b-gamliel-(ii)» a True o ∧ ¬test «rabban-shimon-b-gamliel-(ii)» a False o ↔ ¬a ∧ o := by
  simp [test] at * <;> grind

theorem boundary (a s : Prop) :
    (test «rabban-shimon-b-gamliel-(ii)» a s False ↔ test «rabban-shimon-b-gamliel-(ii)» a s True) ↔ a ∨ ¬s := by
  simp [test] at * <;> grind

end Talmud.GatehouseOverflow
