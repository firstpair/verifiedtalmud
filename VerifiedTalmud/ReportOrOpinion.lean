import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 3:4:5. Rabbi Yose’s own impurity position is contrasted with his transmission of five elders on an uncertain eruv.
MODEL: A conflict requires both personal endorsement of the lenient rule and common treatment of these doubts. Separate those premises.
-/
namespace Talmud.ReportOrOpinion
open Catalog

def test (v : Person) (strict lenient endorsed uniform : Prop) := v=«rabbi-yose-b-chalafta» ∧ strict ∧ lenient ∧ (endorsed ∧ uniform → ¬(strict ∧ lenient))

theorem criterion (e u : Prop) :
    test «rabbi-yose-b-chalafta» True True e u ↔ ¬e ∨ ¬u := by
  simp [test] at * <;> grind

theorem boundary (s l : Prop) :
    test «rabbi-yose-b-chalafta» s l False True ↔ test «rabbi-yose-b-chalafta» s l True False := by
  simp [test] at * <;> grind

end Talmud.ReportOrOpinion
