import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 137a:15-19. Rabbi Meir’s version of Rabbi Joshua’s distinction is explained through the particular actor’s available obligation.
MODEL: Compare the two mistaken cases in the school’s resolution. The personal opportunity implies general availability but the converse is contested. Model exemption under this resolution.
-/
namespace Talmud.SabbathMistakeScope
open Catalog

def test (v w : Person) (p g e : Prop) := v=«rabbi-meir» ∧ w=«rabbi-yehoshua-b-hananyah» ∧ ((p → g) ∧ (e ↔ p))

theorem criterion (g : Prop) :
    test «rabbi-meir» «rabbi-yehoshua-b-hananyah» True g True ∧ test «rabbi-meir» «rabbi-yehoshua-b-hananyah» False g False ↔ g := by
  simp [test,«rabbi-meir»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (p g : Prop) (q : test «rabbi-meir» «rabbi-yehoshua-b-hananyah» p g False) (h : g) :
    ¬p ∧ test «rabbi-meir» «rabbi-yehoshua-b-hananyah» (¬p) g True ∧ ¬test «rabbi-meir» «rabbi-yehoshua-b-hananyah» p g True := by
  simp [test,«rabbi-meir»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.SabbathMistakeScope
