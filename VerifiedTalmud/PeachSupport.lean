import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PeachSupport
open Catalog
set_option autoImplicit false

def support (p : Person) (u t v : Nat) := p=«rabbi-chiyya» ∧ (u≤t ∧ t<v)

def attribution19 : List String := ["אלא", "אמר", "רב", "אשי", "דא\"ל", "עלייה", "זו", "שעל", "גבי", "בית", "זה", "אני", "משכיר", "לך", "דהא", "שעביד", "בית", "לעלייה"]
def attribution20 : List String := ["וכי", "הא", "דאמר", "רבין", "בר", "רב", "אדא", "אמר", "ר'", "יצחק", "מעשה", "באחד", "שאמר", "לחבירו", "דלית", "שעל", "גבי", "פרסק", "זה", "אני", "מוכר", "לך", "ונעקר", "הפרסק", "ובא", "מעשה", "לפני", "רבי", "חייא", "ואמר", "חייב", "אתה", "להעמיד", "לו", "פרסק", "כל", "זמן", "שהדלית", "קיימא"]

def participant (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((attribution19.drop 2).take 2 = ["רב", "אשי"]) else
  if p = «ravin-b-rav-adda» then decide ((attribution20.drop 3).take 4 = ["רבין", "בר", "רב", "אדא"]) else
  if p = «rabbi-yitzhak» then decide ((attribution20.drop 8).take 2 = ["ר'", "יצחק"]) else
  false

theorem duration (u t v : Nat) (x : support «rabbi-chiyya» u t v) : (participant «rav-ashi» = true ∧
     participant «ravin-b-rav-adda» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    (0<v-t ∧ v-t≤v-u) := by
  refine ⟨by decide, ?_⟩
  unfold support at *
  grind

theorem cover (u t v x : Nat) (h : support «rabbi-chiyya» u t v) (y : t≤x) : (participant «rav-ashi» = true ∧
     participant «ravin-b-rav-adda» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    (¬support «rabbi-chiyya» u x v ↔ v-t≤x-t) := by
  refine ⟨by decide, ?_⟩
  unfold support at *
  grind

end Talmud.PeachSupport
