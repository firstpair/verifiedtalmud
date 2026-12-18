import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MinorFlow
open Catalog
set_option autoImplicit false

def analog (p : Person) (a j : Prop) := p=«rava» ∧ a ∧ j

def attribution14 : List String := ["אמר", "רב", "יוסף", "כי", "פשיט", "רבי", "שמעון", "בן", "לקיש", "בזב", "בעי", "הכי", "ראייה", "ראשונה", "של", "זב", "קטן", "מהו", "שתטמא", "במגע", "(ויקרא", "טו,", "לב)", "זאת", "תורת", "הזב", "ואשר", "תצא", "ממנו", "שכבת", "זרע", "אמר", "רחמנא"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((attribution14.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution14.drop 5).take 4 = ["רבי", "שמעון", "בן", "לקיש"]) else
  false

theorem gap (a j m : Prop) (h : analog «rava» a j) : (participant «rav-yosef-b-chiyya» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    (¬(a ∧ m) ↔ ¬m) := by
  refine ⟨by decide, ?_⟩
  unfold analog at *
  grind

theorem separate (a j : Prop) : (participant «rav-yosef-b-chiyya» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    (analog «rava» a j ∧ ¬analog «rava» a False ↔ a ∧ j) := by
  refine ⟨by decide, ?_⟩
  unfold analog at *
  grind

end Talmud.MinorFlow
