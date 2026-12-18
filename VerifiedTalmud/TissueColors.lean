import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TissueColors
open Catalog
set_option autoImplicit false

def tissue (p : Person) (c b i : Prop) := p=«rabbi-yehudah-b-ilai» ∧ i ∨ p=«shmuel-(amora)» ∧ (i → c ∨ b)

def attribution12 : List String := ["איני", "והא", "כי", "אתא", "רב", "הושעיא", "מנהרדעא", "אתא", "ואייתי", "מתניתא", "בידיה", "המפלת", "חתיכה", "אדומה", "שחורה", "ירוקה", "ולבנה", "אם", "יש", "עמה", "דם", "טמאה", "ואם", "לאו", "טהורה", "רבי", "יהודה", "אומר", "בין", "כך", "ובין", "כך", "טמאה", "קשיא", "לשמואל", "בחדא", "ולרבי", "יוחנן", "בתרתי"]

def participant (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((attribution12.drop 4).take 2 = ["רב", "הושעיא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution12.drop 36).take 2 = ["ולרבי", "יוחנן"]) else
  false

theorem outside (c b i : Prop) (x : tissue «rabbi-yehudah-b-ilai» c b i) (y : tissue «shmuel-(amora)» c b i) (z : ¬b) : (participant «rav-hoshaya» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (c) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shmuel-(amora)» := by decide
  unfold tissue at *
  grind

theorem green (b i : Prop) (x : tissue «rabbi-yehudah-b-ilai» False b i) : (participant «rav-hoshaya» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (¬tissue «shmuel-(amora)» False b i ↔ ¬b) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shmuel-(amora)» := by decide
  unfold tissue at *
  grind

end Talmud.TissueColors
