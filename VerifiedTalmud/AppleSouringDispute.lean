import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 10:1:7. Rabbi Abbahu reports Rabbi Yose bar Hanina’s restriction of the souring dispute to juice.
MODEL: Restrict to juice versus solid pulp in the cited case. Let j indicate juice, r the permissive position of Rabbi Yose and p permission. Treat plain permission with pulp as common ground.
-/
namespace Talmud.AppleSouringDispute
open Catalog

def test (v w : Person) (j r p : Prop) := v=«rabbi-abahu» ∧ w=«rabbi-yose-b-chanina» ∧ ((r → p) ∧ (¬j → p) ∧ (j ∧ ¬r → ¬p))

theorem criterion (j p : Prop) :
    test «rabbi-abahu» «rabbi-yose-b-chanina» j True p ∧ test «rabbi-abahu» «rabbi-yose-b-chanina» j False p ↔ ¬j ∧ p := by
  simp [test,«rabbi-abahu»,«rabbi-yose-b-chanina»] at * <;> grind

theorem boundary (j r : Prop) :
    test «rabbi-abahu» «rabbi-yose-b-chanina» j r True ∧ test «rabbi-abahu» «rabbi-yose-b-chanina» (¬j) r False ↔ ¬j ∧ ¬r := by
  simp [test,«rabbi-abahu»,«rabbi-yose-b-chanina»] at * <;> grind

end Talmud.AppleSouringDispute
