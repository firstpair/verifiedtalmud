import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PorridgeTest
open Catalog
set_option autoImplicit false

def explanation (p : Person) (r a : Prop) := p=«abaye» ∧ ((r → a))

def attribution15 : List String := ["איכא", "דאמרי", "אמר", "אביי", "לא", "שנו", "אלא", "תבשיל", "אבל", "פת", "לא", "מאי", "טעמא", "אילימא", "דמידי", "דלא", "שכיח", "בעינן", "ופת", "שכיחא", "והא", "דייסא", "לא", "שכיחא", "ואמר", "רב", "נחומי", "בר", "זכריה", "משמיה", "דאביי", "אין", "מערבין", "בדייסא", "אלא", "מידי", "דמלפת", "בעינן", "ופת", "לא", "מלפתא", "ודייסא", "נמי", "לא", "מלפתא", "דאמר", "ר'", "זירא", "הני", "בבלאי", "טפשאי", "דאכלי", "נהמא", "בנהמא"]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution15.drop 46).take 2 = ["ר'", "זירא"]) else
  if p = «rav-nehumi-bar-zekharya» then decide ((attribution15.drop 25).take 4 = ["רב", "נחומי", "בר", "זכריה"]) else
  false

theorem refute (r : Prop) (x : explanation «abaye» r False) : (participant «rav-zera» = true ∧
     participant «rav-nehumi-bar-zekharya» = true) ∧
    (¬r ∧ ¬explanation «abaye» True False) := by
  refine ⟨by decide, ?_⟩
  unfold explanation at *
  grind

theorem limit (a : Prop) : (participant «rav-zera» = true ∧
     participant «rav-nehumi-bar-zekharya» = true) ∧
    ((explanation «abaye» True a ∧ explanation «abaye» False a) ↔ a) := by
  refine ⟨by decide, ?_⟩
  unfold explanation at *
  grind

end Talmud.PorridgeTest
