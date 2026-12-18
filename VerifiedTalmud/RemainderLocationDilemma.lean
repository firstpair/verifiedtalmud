import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 74a:10-12. Rabbi Yohanan questions how Rabbi Elazar son of Rabbi Shimon’s destination differs from his father’s.
MODEL: Test the dilemma assuming upper placement duplicates the father and lower placement is possible only as disposal. Require the view to differ and allow the objection to disposal to be switched on.
-/
namespace Talmud.RemainderLocationDilemma
open Catalog

def test (v w : Person) (u d o : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-elazar-b-shimon» ∧ (¬u ∧ (¬u → d) ∧ (o → ¬d))

def attribution10 : List String := ["תניא", "אידך", "רבי", "שמעון", "אומר", "מנחת", "חוטא", "של", "כהנים", "נקמצת", "והקומץ", "קרב", "בפני", "עצמו", "והשירים", "קריבין", "בפני", "עצמן", "ר'", "אלעזר", "בר'", "שמעון", "אומר", "הקומץ", "קרב", "בעצמו", "והשירים", "מתפזרין", "על", "בית", "הדשן"]
def attribution11 : List String := ["אמר", "ר'", "חייא", "בר", "אבא", "הוי", "בה", "רבי", "יוחנן", "בית", "הדשן", "דהיכא", "אי", "דלמעלה", "היינו", "אבוה", "אי", "דלמטה", "יש", "לך", "דבר", "שקרב", "למטה"]
def attribution12 : List String := ["אמר", "ליה", "רבי", "אבא", "דלמא", "לאיבוד", "אחיכו", "עליה", "וכי", "יש", "לך", "דבר", "שקרב", "לאיבוד"]

def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((attribution10.drop 2).take 3 = ["רבי", "שמעון", "אומר"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((attribution11.drop 0).take 5 = ["אמר", "ר'", "חייא", "בר", "אבא"]) else
  if p = «rabbi-abba» then decide ((attribution12.drop 0).take 4 = ["אמר", "ליה", "רבי", "אבא"]) else
  false

theorem criterion (u d o : Prop) (h : test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-shimon» u d o) :
    (participant «shimon-bar-yochai» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-abba» = true) ∧
    (d ∧ ¬o ∧ ¬u) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-shimon»] at * <;> grind

theorem boundary (u d : Prop) :
    (participant «shimon-bar-yochai» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-abba» = true) ∧
    (test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-shimon» u d False ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-shimon» u d True ↔ ¬u ∧ d) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-shimon»] at * <;> grind

end Talmud.RemainderLocationDilemma
