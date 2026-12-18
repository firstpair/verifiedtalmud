import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 124b:9-12. Rava interprets Rabbi Akiva’s criterion for carrying as requiring eligibility for contact on every side.
MODEL: Compare inner and outer contact possibilities for the stated hide.
-/
namespace Talmud.ContactCoverage
open Catalog

def test (v : Person) (inside outside : Prop) := v=«rabbi-akiva» ∧ inside ∧ outside

def attribution9 : List String := ["מתיב", "רב", "עוקבא", "בר", "חמא", "בנבלתם", "ולא", "בעור", "שיש", "עליו", "ב'", "חצאי", "זיתים"]
def attribution10 : List String := ["יכול", "אף", "במשא", "ת\"ל", "(ויקרא", "יא,", "כה)", "והנושא", "יטמא", "דברי", "רבי", "ישמעאל", "רבי", "עקיבא", "אומר", "הנוגע", "והנושא", "את", "שבא", "לכלל", "מגע", "בא", "לכלל", "משא", "לא", "בא", "לכלל", "מגע", "לא", "בא", "לכלל", "משא"]
def attribution12 : List String := ["אמר", "רבא", "הכי", "קאמר", "את", "שבא", "לכלל", "מגע", "בכל", "צד", "בא", "לכלל", "משא", "לא", "בא", "לכלל", "מגע", "בכל", "צד", "לא", "בא", "לכלל", "משא"]

def participant (p : Person) : Bool :=
  if p = «mar-ukva-b-chama» then decide ((attribution9.drop 1).take 4 = ["רב", "עוקבא", "בר", "חמא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution10.drop 10).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rava» then decide ((attribution12.drop 1).take 1 = ["רבא"]) else
  false

theorem gap (i o : Prop) :
    (participant «mar-ukva-b-chama» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rava» = true) ∧
    (((i ∨ o) ∧ ¬test «rabbi-akiva» i o) ↔ ¬(i ↔ o)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem objection (i o : Prop) (h : i) :
    (participant «mar-ukva-b-chama» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rava» = true) ∧
    ((¬test «rabbi-akiva» i o ↔ ¬o)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ContactCoverage
