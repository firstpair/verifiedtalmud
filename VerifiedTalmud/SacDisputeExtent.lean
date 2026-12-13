import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 25a:7-8. Resh Lakish reports a dispute only for turbid fluid, Rabbi Yehoshua ben Levi locates one for clear fluid.
MODEL: Test whether a dispute exists, not the underlying status. Preserve both interpretations of whether the latter also includes turbidity as the unresolved parameter.
-/
namespace Talmud.SacDisputeExtent
open Catalog

def test (v : Person) (t c : Prop) := v=«rabbi-shimon-b-lakish» ∧ ¬c ∨ v=«rabbi-yehoshua-b-levi» ∧ (c ∨ t)

theorem criterion (t c : Prop) :
    (test «rabbi-shimon-b-lakish» t c ↔ test «rabbi-yehoshua-b-levi» t c) ↔ ¬c ∧ t := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yehoshua-b-levi»] at * <;> grind

theorem boundary (c : Prop) :
    (test «rabbi-yehoshua-b-levi» True c ↔ test «rabbi-yehoshua-b-levi» False c) ∧ test «rabbi-yehoshua-b-levi» True c ↔ c := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yehoshua-b-levi»] at * <;> grind

end Talmud.SacDisputeExtent
