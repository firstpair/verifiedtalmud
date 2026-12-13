import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 8:3:3. The account of Rabbi Hiyya’s figs distinguishes knowing the cause of the marks from continuous watching.
MODEL: Let k represent a known explanation of visible marks and w continuous watching excluding prior damage. Compare explaining the visible marks alone with meeting the further objection. Model this textual defense only.
-/
namespace Talmud.FigObservationDefense
open Catalog

def test (v : Person) (k w p : Prop) := v=«rabbi-chiyya» ∧ (k ∧ (p → w))

theorem criterion (k w : Prop) :
    test «rabbi-chiyya» k w False ∧ ¬test «rabbi-chiyya» k w True ↔ k ∧ ¬w := by
  simp [test] at * <;> grind

theorem boundary (k p : Prop) :
    test «rabbi-chiyya» k True p ∧ ¬test «rabbi-chiyya» k False p ↔ k ∧ p := by
  simp [test] at * <;> grind

end Talmud.FigObservationDefense
