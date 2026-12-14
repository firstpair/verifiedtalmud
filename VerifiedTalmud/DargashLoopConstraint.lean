import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 27a:12-14. Rabban Shimon ben Gamliel’s loops and Rabbi Yirmeya’s internal lacing test the proposed dargash.
MODEL: Any identification needs loops and internal lacing. The rejected good-fortune bed is assumed to lack the former as in the objection.
-/
namespace Talmud.DargashLoopConstraint
open Catalog

def test (v w : Person) (g l i : Prop) := v=«rabban-shimon-b-gamliel-(ii)» ∧ w=«rabbi-yirmeyah» ∧ ((g → ¬l) ∧ l ∧ i)

theorem criterion (g l i : Prop) (h : test «rabban-shimon-b-gamliel-(ii)» «rabbi-yirmeyah» g l i) :
    ¬g ∧ ¬test «rabban-shimon-b-gamliel-(ii)» «rabbi-yirmeyah» g i False ∧ ¬test «rabban-shimon-b-gamliel-(ii)» «rabbi-yirmeyah» True l i := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabbi-yirmeyah»] at * <;> grind

theorem boundary (g i : Prop) :
    (test «rabban-shimon-b-gamliel-(ii)» «rabbi-yirmeyah» g True i ∨ test «rabban-shimon-b-gamliel-(ii)» «rabbi-yirmeyah» g False i) ↔ ¬g ∧ i := by
  simp [test,«rabban-shimon-b-gamliel-(ii)»,«rabbi-yirmeyah»] at * <;> grind

end Talmud.DargashLoopConstraint
