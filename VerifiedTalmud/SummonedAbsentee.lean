import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SummonedAbsentee
open Catalog
set_option autoImplicit false

def hearing (p : Person) (o s n a e : Prop) := p=«mar-ukva» ∧ ((e ↔ o ∧ s ∧ n ∧ a))

def attribution6 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "מקבלין", "עדים", "שלא", "בפני", "בעל", "דין", "אמר", "מר", "עוקבא", "לדידי", "מיפרשא", "לי", "מיניה", "דשמואל", "כגון", "דפתחו", "ליה", "בדיניה", "ושלחו", "ליה", "ולא", "אתא", "אבל", "לא", "פתחו", "ליה", "בדינא", "מצי", "א\"ל", "אנא", "לב\"ד", "הגדול", "אזילנא"]
def attribution7 : List String := ["אי", "הכי", "כי", "פתחו", "ליה", "נמי", "מצי", "א\"ל", "לב\"ד", "הגדול", "אזילנא", "אמר", "רבינא", "כגון", "דנקט", "דיסקא", "מבית", "דין", "הגדול"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution6.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((attribution6.drop 3).take 2 = ["אמר", "שמואל"]) else
  if p = «ravina-unspecified» then decide ((attribution7.drop 12).take 1 = ["רבינא"]) else
  false

theorem objection (o s n a e : Prop) (x : hearing «mar-ukva» o s n a e) (h : o ∧ s ∧ n) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «ravina-unspecified» = true) ∧
    ((e ↔ a) ∧ (¬e → ¬a)) := by
  refine ⟨by decide, ?_⟩
  unfold hearing at *
  grind

theorem license (o s n a e : Prop) (x : hearing «mar-ukva» o s n a e) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «ravina-unspecified» = true) ∧
    ((hearing «mar-ukva» o s n (¬a) e ↔ ¬o ∨ ¬s ∨ ¬n)) := by
  refine ⟨by decide, ?_⟩
  unfold hearing at *
  grind

end Talmud.SummonedAbsentee
