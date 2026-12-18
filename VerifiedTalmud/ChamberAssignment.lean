import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 19a:1-7. Rav Pappa gives two named chambers on opposite sides. The cited evidence locates one north and another near the southern Water Gate.
MODEL: Test the directional constraint alone before assigning the names. North is represented by truth.
-/
namespace Talmud.ChamberAssignment
open Catalog

def test (v : Person) (parhedrin avtinas : Prop) := v=«rav-pappa» ∧ ((parhedrin ∧ ¬avtinas) ∨ (avtinas ∧ ¬parhedrin))

def attribution3 : List String := ["ג'", "שבצפון", "לשכת", "העץ", "לשכת", "הגולה", "לשכת", "הגזית", "לשכת", "העץ", "אמר", "ר'", "אליעזר", "בן", "יעקב", "שכחתי", "מה", "היתה", "משמשת", "אבא", "שאול", "אומר", "לשכת", "כ\"ג", "היתה", "אחורי", "שתיהן", "וגג", "שלשתן", "שוה"]
def attribution5 : List String := ["אחת", "בדרום", "דתנן", "שבעה", "שערים", "היו", "בעזרה", "ג'", "בצפון", "וג'", "בדרום", "ואחד", "במזרח", "שבדרום", "שער", "הדלקה", "שני", "לו", "שער", "הקרבן", "שלישי", "לו", "שער", "המים", "שבמזרח", "שער", "נקנור", "ושתי", "לשכות", "היו", "שם", "אחת", "בימינו", "ואחת", "בשמאלו", "אחת", "לשכת", "פנחס", "המלבש", "ואחת", "לשכת", "עושי", "חביתין"]

def participant (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-middot» then decide ((attribution3.drop 11).take 4 = ["ר'", "אליעזר", "בן", "יעקב"]) else
  if p = «abba-shaul» then decide ((attribution3.drop 19).take 2 = ["אבא", "שאול"]) else
  if p = «nikanor» then decide ((attribution5.drop 25).take 2 = ["שער", "נקנור"]) else
  if p = «pinchas-the-clothier» then decide ((attribution5.drop 37).take 2 = ["פנחס", "המלבש"]) else
  false

theorem determine (p a : Prop) :
    (participant «eliezer-ben-yaakov-middot» = true ∧
     participant «abba-shaul» = true ∧
     participant «nikanor» = true ∧
     participant «pinchas-the-clothier» = true) ∧
    (test «rav-pappa» p a ↔ (a ↔ ¬p)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem underdetermined (p : Prop) :
    (participant «eliezer-ben-yaakov-middot» = true ∧
     participant «abba-shaul» = true ∧
     participant «nikanor» = true ∧
     participant «pinchas-the-clothier» = true) ∧
    ((∃ a, test «rav-pappa» p a) ∧ (∃ a, test «rav-pappa» (¬p) a)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨⟨¬p,(determine p (¬p)).2.mpr Iff.rfl⟩,⟨¬¬p,(determine (¬p) (¬¬p)).2.mpr Iff.rfl⟩⟩

end Talmud.ChamberAssignment
