import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 47a:3. Rav Yosef recommends Rabbi Yohanan through the precedent of sitting outside in the alternative report.
MODEL: Compare that recommendation with the concluding rule. The flag f selects the final ruling, s sitting inside, and b blessing over residence. Keep the blessing of time separate.
-/
namespace Talmud.EighthDayOutsidePrecedent
open Catalog

def test (v w : Person) (f s b : Prop) := v=«rav-yosef-b-chiyya» ∧ w=«rabbi-yochanan-b-napacha» ∧ (¬b ∧ (s ↔ f))

def attribution3 : List String := ["איכא", "דאמרי", "ברוכי", "כולי", "עלמא", "לא", "פליגי", "דלא", "מברכינן", "כי", "פליגי", "למיתב", "למ\"ד", "שבעה", "לסוכה", "מיתב", "יתבינן", "ולמ\"ד", "שמיני", "לזה", "ולזה", "מיתב", "נמי", "לא", "יתבינן", "אמר", "רב", "יוסף", "נקוט", "דר'", "יוחנן", "בידך", "דמרא", "דשמעת'", "מני", "רב", "יהודה", "בריה", "דרב", "שמואל", "בר", "שילת", "ובשמיני", "ספק", "שביעי", "לבר", "מסוכה", "יתיב", "והלכתא", "מיתב", "יתבינן", "ברוכי", "לא", "מברכינן"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-rav-shmuel-b-shilat» then decide ((attribution3.drop 35).take 7 = ["רב", "יהודה", "בריה", "דרב", "שמואל", "בר", "שילת"]) else
  if p = «rabbi-shmuel-b-shilat» then decide ((attribution3.drop 38).take 4 = ["דרב", "שמואל", "בר", "שילת"]) else
  false

theorem criterion (s b : Prop) :
    (participant «rav-yehudah-b-rav-shmuel-b-shilat» = true ∧
     participant «rabbi-shmuel-b-shilat» = true) ∧
    ((test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» True s b ∨ test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» False s b) ↔ ¬b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yosef-b-chiyya»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (f s b : Prop) (h : test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» f s b) :
    (participant «rav-yehudah-b-rav-shmuel-b-shilat» = true ∧
     participant «rabbi-shmuel-b-shilat» = true) ∧
    (test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» (¬f) (¬s) b ∧ ¬test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» (¬f) s b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yosef-b-chiyya»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.EighthDayOutsidePrecedent
