import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LocalAndGeneral
open Catalog
set_option autoImplicit false

def support (p : Person) (l g e : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (l ∨ g ∧ ¬e)

def attribution4 : List String := ["רשב\"ג", "אומר", "ימכרם", "בבית", "דין", "מפני", "שהוא", "כמשיב", "אבידה", "לבעלים:", "אתמר", "רבי", "אבא", "ברבי", "יעקב", "א\"ר", "יוחנן", "הלכה", "כר\"ש", "ב\"ג", "ורבא", "אמר", "רב", "נחמן", "הלכה", "כדברי", "חכמים"]
def attribution5 : List String := ["והא", "אמרה", "ר'", "יוחנן", "חדא", "זמנא", "דאמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "כל", "מקום", "ששנה", "רבן", "שמעון", "בן", "גמליאל", "במשנתינו", "הלכה", "כמותו", "חוץ", "מערב", "וצידן", "וראיה", "אחרונה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba-b-yaakov» then decide ((attribution4.drop 11).take 4 = ["רבי", "אבא", "ברבי", "יעקב"]) else
  if p = «rava» then decide ((attribution4.drop 20).take 1 = ["ורבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((attribution4.drop 22).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((attribution5.drop 7).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution5.drop 16).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem specific (g e : Prop) : (participant «rabbi-abba-b-yaakov» = true ∧
     participant «rava» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    ((support «rabbi-yochanan-b-napacha» True g e ∧ ¬ support «rabbi-yochanan-b-napacha» False g e) ↔ ¬g ∨ e) := by
  refine ⟨by decide, ?_⟩
  unfold support at *
  grind

theorem indeterminate (l e : Prop) : (participant «rabbi-abba-b-yaakov» = true ∧
     participant «rava» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    ((support «rabbi-yochanan-b-napacha» l True e ∧ support «rabbi-yochanan-b-napacha» l False e) ↔ l) := by
  refine ⟨by decide, ?_⟩
  unfold support at *
  grind

end Talmud.LocalAndGeneral
