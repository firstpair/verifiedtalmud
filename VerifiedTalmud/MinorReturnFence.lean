import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MinorReturnFence
open Catalog
set_option autoImplicit false

def decree (p : Person) (o g : Prop) := p=«rav-ashi» ∧ (o ∨ g)

def attribution7 : List String := ["רב", "אשי", "אמר", "היינו", "טעמא", "דרבי", "אלעזר", "דגזר", "הני", "משום", "יתומה", "בחיי", "האב", "והחזירה", "הכי", "נמי", "מסתברא", "מדקתני", "סיפא", "קטנה", "שהשיאה", "אביה", "ונתגרשה", "כיתומה", "בחיי", "האב", "והחזירה", "דברי", "הכל", "שאסורה", "ליבם"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((attribution7.drop 4).take 3 = ["טעמא", "דרבי", "אלעזר"]) else
  false

theorem outside (o g : Prop) : (participant «rabbi-elazar-b-shamua» = true) ∧
    ((decree «rav-ashi» o g ∧ ¬o) ↔ g ∧ ¬o) := by
  refine ⟨by decide, ?_⟩
  unfold decree at *
  grind

theorem diagnosis (o g h : Prop) : (participant «rabbi-elazar-b-shamua» = true) ∧
    (((decree «rav-ashi» o g ↔ decree «rav-ashi» o h) ↔ o ∨ (g ↔ h))) := by
  refine ⟨by decide, ?_⟩
  unfold decree at *
  grind

end Talmud.MinorReturnFence
