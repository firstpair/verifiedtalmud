import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 134a:6-7. Rav Yosef answers Abaye by distinguishing the appearance of selection when using the same strainer.
MODEL: Test whether a rule based solely on the utensil could reproduce a different outcome for mustard and egg.
-/
namespace Talmud.MustardAppearance
open Catalog

def test (v w : Person) (m e : Prop) := v=«abaye» ∧ w=«rav-yosef-b-chiyya» ∧ (m ∧ ¬e)

theorem criterion (m e : Prop) (q : test «abaye» «rav-yosef-b-chiyya» m e) (u : Prop) :
    ¬((m ↔ u) ∧ (e ↔ u)) := by
  simp [test,«abaye»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (m e : Prop) (q : test «abaye» «rav-yosef-b-chiyya» m e) (x y : Prop) :
    ((m ∧ x) ↔ (e ∧ y)) ↔ ¬x := by
  simp [test,«abaye»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.MustardAppearance
