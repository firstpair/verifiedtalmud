import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 4:4:3. Rabban Shimon ben Gamliel permits training in another’s field under a furrow restriction beyond the dunes case.
MODEL: Represent the ordinary dune setting separately from the extension to another field with no adjoining furrow. The flag selects the broader report.
-/
namespace Talmud.TrainingFurrowLimit
open Catalog

def test (v : Person) (q d f p : Prop) := v=«rabban-shimon-b-gamliel-(ii)» ∧ (d ∨ q ∧ f ∧ ¬p)

theorem criterion (d f p : Prop) :
    test «rabban-shimon-b-gamliel-(ii)» True d f p ∧ ¬test «rabban-shimon-b-gamliel-(ii)» False d f p ↔ ¬d ∧ f ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (d f p : Prop) (h : test «rabban-shimon-b-gamliel-(ii)» True d f p) :
    ¬test «rabban-shimon-b-gamliel-(ii)» True d f True ↔ ¬d ∧ f := by
  simp [test] at * <;> grind

end Talmud.TrainingFurrowLimit
