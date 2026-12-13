import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 2:7:3. Rabban Shimon ben Gamliel extends the presumption of priesthood from teruma to first tithe.
MODEL: Distinguish receipt supporting the presumption from court distribution explainable by inheritance. Apply the qualification only to the evidence being evaluated and do not infer actual lineage.
-/
namespace Talmud.FirstTithePresumption
open Catalog

def test (v : Person) (t m c : Prop) := v=«rabban-shimon-b-gamliel-(ii)» ∧ ((t ∨ m) ∧ ¬c)

theorem criterion (t m c : Prop) :
    (test «rabban-shimon-b-gamliel-(ii)» t m c ∧ ¬test «rabban-shimon-b-gamliel-(ii)» t False c) ↔ m ∧ ¬t ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (t m c : Prop) (h : test «rabban-shimon-b-gamliel-(ii)» t m c) :
    ¬test «rabban-shimon-b-gamliel-(ii)» t m True ∧ (test «rabban-shimon-b-gamliel-(ii)» t False c ∧ test «rabban-shimon-b-gamliel-(ii)» False m c ↔ t ∧ m) := by
  simp [test] at * <;> grind

end Talmud.FirstTithePresumption
