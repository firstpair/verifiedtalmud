import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 62b:15. Rabbi Akiva accepts a commitment to study upon betrothal, then returns after twelve years of study.
MODEL: Assume betrothal precedes or coincides with departure, measuring dates in whole years and allowing an unspecified interval before leaving. The conditional promise itself fixes no departure date.
-/
namespace Talmud.AkivaStudyReturn
open Catalog

def test (v : Person) (b d r : Nat) := v=«rabbi-akiva» ∧ (b≤d ∧ r=d+12)

def attribution15 : List String := ["ר\"ע", "רעיא", "דבן", "כלבא", "שבוע", "הוה", "חזיתיה", "ברתיה", "דהוה", "צניע", "ומעלי", "אמרה", "ליה", "אי", "מקדשנא", "לך", "אזלת", "לבי", "רב", "אמר", "לה", "אין", "איקדשא", "ליה", "בצינעה", "ושדרתיה", "שמע", "אבוה", "אפקה", "מביתיה", "אדרה", "הנאה", "מנכסיה", "אזיל", "יתיב", "תרי", "סרי", "שנין", "בבי", "רב", "כי", "אתא", "אייתי", "בהדיה", "תרי", "סרי", "אלפי", "תלמידי", "שמעיה", "לההוא", "סבא", "דקאמר", "לה", "עד", "כמה"]

def participant (p : Person) : Bool :=
  if p = «kalva-savua» then decide ((attribution15.drop 2).take 3 = ["דבן", "כלבא", "שבוע"]) else
  false

theorem criterion (b d r : Nat) (q : test «rabbi-akiva» b d r) :
    (participant «kalva-savua» = true) ∧
    (r-b=12+(d-b) ∧ (r=b+12 ↔ d=b)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem boundary (b r : Nat) :
    (participant «kalva-savua» = true) ∧
    (test «rabbi-akiva» b (r-12) r ↔ b+12≤r) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.AkivaStudyReturn
