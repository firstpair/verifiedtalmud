import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 43b:9. The corrected report attributes Ulla’s reassurance to the lodged case and regards loose finds as routine.
MODEL: Let l mean lodged rather than loose, r the corrected version and c concern. Compare the initial speaker’s account with the correction without assigning a particular Rav Kahana identity.
-/
namespace Talmud.ThornReportContrast
open Catalog

def test (v : Person) (l r c : Prop) := v=«ulla» ∧ ((¬l → ¬c) ∧ (r → ¬c) ∧ (l ∧ ¬r → c))

def attribution9 : List String := ["יתיב", "ההוא", "מרבנן", "קמיה", "דרב", "כהנא", "ויתיב", "וקאמר", "נמצאת", "אתמר", "אבל", "ישב", "חיישינן", "אמר", "להו", "רב", "כהנא", "לא", "תציתו", "ליה", "ישב", "איתמר", "אבל", "נמצאת", "לא", "איצטריך", "ליה", "לעולא", "דכולהו", "חיוי", "ברייתא", "קוצי", "אכלן"]

def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution9.drop 15).take 2 = ["רב", "כהנא"]) else
  false

theorem criterion (l c : Prop) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    (test «ulla» l True c ∧ test «ulla» l False c ↔ ¬l ∧ ¬c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (l r : Prop) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    (test «ulla» l r True ∧ test «ulla» (¬l) r False ↔ l ∧ ¬r) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ThornReportContrast
