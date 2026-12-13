import VerifiedTalmud.Catalog
/-! 3:5:4–5. Test the two lists of necessary acts separately, keeping the calendar and other premises fixed. The term “release” here means freeing slaves. Do not use the bracketed rationale to resolve the dispute. -/
namespace Talmud.JubileeMarkers
open Catalog

def marked (who : Person) (_land release horn : Prop) :=
  (who = «rabbi-yehudah-b-ilai» ∧ release) ∨ (who = «rabbi-yose-b-chalafta» ∧ horn)

theorem separates (l r h : Prop) :
    (marked «rabbi-yehudah-b-ilai» l r h ↔ marked «rabbi-yose-b-chalafta» l r h) ↔ (r ↔ h) := by
  have d : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [marked,d,Ne.symm d]

theorem both (l r h : Prop) :
    marked «rabbi-yehudah-b-ilai» l r h ∧ marked «rabbi-yose-b-chalafta» l r h ↔ r ∧ h := by
  have d : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [marked,d,Ne.symm d]

theorem courtAlone (l h : Prop) :
    (∀ r : Prop, marked «rabbi-yose-b-chalafta» l r h) ∧ ¬ (∀ r : Prop, marked «rabbi-yehudah-b-ilai» l r h) ↔ h := by
  have d : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [marked,d,Ne.symm d]
  exact fun _ => ⟨False, id⟩

end Talmud.JubileeMarkers
