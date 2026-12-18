import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SignificantLoaves
open Catalog
set_option autoImplicit false

def significant (p : Person) (s b : Prop) := p=«rabbi-akiva» ∧ (s ∨ b)

def attribution14 : List String := ["שהיה", "רבי", "מאיר", "אומר", "את", "שדרכו", "למנות", "מקדש", "וחכמים", "אומרים", "אינו", "מקדש", "אלא", "ששה", "דברים", "בלבד", "רבי", "עקיבא", "אומר", "שבעה", "ואלו", "הן", "אגוזי", "פרך", "ורמוני", "באדן", "וחביות", "סתומות", "וחלפי", "תרדין", "וקלחי", "כרוב", "ודלעת", "יונית", "רבי", "עקיבא", "מוסיף", "אף", "ככרות", "של", "בעל", "הבית"]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution14.drop 0).take 4 = ["שהיה", "רבי", "מאיר", "אומר"]) else
  false

theorem loaf (s b : Prop) : (participant «rabbi-meir» = true) ∧
    ((significant «rabbi-akiva» s b ∧ ¬s) ↔ b ∧ ¬s) := by
  refine ⟨by decide, ?_⟩
  unfold significant at *
  grind

theorem mixture (s b t : Prop) : (participant «rabbi-meir» = true) ∧
    ((significant «rabbi-akiva» s b ∧ ¬significant «rabbi-akiva» s t) ↔ ¬s ∧ b ∧ ¬t) := by
  refine ⟨by decide, ?_⟩
  unfold significant at *
  grind

end Talmud.SignificantLoaves
