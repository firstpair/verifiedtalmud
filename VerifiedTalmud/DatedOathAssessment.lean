import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 3:9:3-5. The dated case of eating after opposite oaths receives two assessments from Rabbi Yohanan and Reish Lakish.
MODEL: Record fulfillment only, without equating nonfulfillment with formal invalidation. Compare the earlier instruction to follow the first oath without extending that ruling to settle the dated dispute.
-/
namespace Talmud.DatedOathAssessment
open Catalog

def test (v : Person) (a b : Prop) := ¬b ∧ (v=«rabbi-yochanan-b-napacha» ∧ a ∨ v=«rabbi-shimon-b-lakish» ∧ ¬a)

theorem criterion (a b x y : Prop) (h : test «rabbi-yochanan-b-napacha» a b) (k : test «rabbi-shimon-b-lakish» x y) :
    (b ↔ y) ∧ ¬(a ↔ x) ∧ ¬(x ∨ y) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (a b : Prop) :
    (test «rabbi-yochanan-b-napacha» a b ∨ test «rabbi-shimon-b-lakish» a b) ∧ (a ∨ b) ↔ test «rabbi-yochanan-b-napacha» a b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.DatedOathAssessment
