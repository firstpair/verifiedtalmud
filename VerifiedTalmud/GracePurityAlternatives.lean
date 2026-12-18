import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 22b:11-12. Rav Pappa proposes his nine kav while Rav Huna son of Rav Yehoshua claims no need of either measure.
MODEL: Compare eligibility on just these grounds under the stricter reported group rule and its rejection. Do not equate the poured quantity with immersion or resolve other requirements.
-/
namespace Talmud.GracePurityAlternatives
open Catalog

def test (v : Person) (g : Prop) := v=«rav-pappa» ∧ ¬g ∨ v=«rav-huna-b-r-yehoshua»

def attribution11 : List String := ["רב", "פפא", "ורב", "הונא", "בריה", "דרב", "יהושע", "ורבא", "(ברבי)", "בר", "שמואל", "כריכו", "ריפתא", "בהדי", "הדדי", "א\"ל", "רב", "פפא", "הבו", "לי", "לדידי", "לברוך", "דנפול", "עילואי", "ט'", "קבין", "אמר", "להו", "רבא", "(ברבי)", "[בר]", "שמואל", "תנינא", "במה", "דברים", "אמורים", "לעצמו", "אבל", "לאחרים", "מ'", "סאה", "אלא", "הבו", "לי", "לדידי", "לברוך", "דנפול", "עילואי", "ארבעים", "סאה", "אמר", "להו", "רב", "הונא", "הבו", "לי", "לדידי", "לברוך", "דליכא", "עילואי", "לא", "האי", "ולא", "האי"]
def attribution12 : List String := ["רב", "חמא", "טביל", "במעלי", "יומא", "דפסחא", "להוציא", "רבים", "ידי", "חובתן", "ולית", "הלכתא", "כוותיה:"]

def participant (p : Person) : Bool :=
  if p = «rava-bar-shmuel» then decide ((attribution11.drop 7).take 4 = ["ורבא", "(ברבי)", "בר", "שמואל"]) else
  if p = «rav-hama» then decide ((attribution12.drop 0).take 2 = ["רב", "חמא"]) else
  false

theorem criterion (g : Prop) :
    (participant «rava-bar-shmuel» = true ∧
     participant «rav-hama» = true) ∧
    (test «rav-huna-b-r-yehoshua» g ∧ ¬test «rav-pappa» g ↔ g) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

theorem boundary (g h : Prop) :
    (participant «rava-bar-shmuel» = true ∧
     participant «rav-hama» = true) ∧
    ((test «rav-pappa» g ∧ test «rav-pappa» h ↔ ¬g ∧ ¬h) ∧ test «rav-huna-b-r-yehoshua» g ∧ test «rav-huna-b-r-yehoshua» h) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> grind

end Talmud.GracePurityAlternatives
