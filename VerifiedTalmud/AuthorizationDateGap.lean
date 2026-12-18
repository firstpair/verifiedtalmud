import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AuthorizationDateGap
open Catalog
set_option autoImplicit false

def distinction (p : Person) (e f g : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((g ↔ ¬e ∧ f))

def attribution3 : List String := ["יתיב", "מרימר", "וקאמר", "להא", "שמעתא", "אמר", "ליה", "רבינא", "למרימר", "אלא", "הא", "דאמר", "ר'", "יוחנן", "גזירה", "שמא", "יגבה", "מזמן", "ראשון", "נימא", "לא", "ניתן", "ליכתב", "א\"ל", "הכי", "השתא", "התם", "נהי", "דלא", "ניתן", "ליכתב", "מזמן", "ראשון", "אבל", "ניתן", "ליכתב", "מזמן", "שני", "הכא", "לא", "ניתן", "ליכתב", "כלל"]

def participant (p : Person) : Bool :=
  if p = «mareimar» then decide ((attribution3.drop 0).take 2 = ["יתיב", "מרימר"]) else
  if p = «ravina-unspecified» then decide ((attribution3.drop 7).take 1 = ["רבינא"]) else
  false

theorem antedated (e f g : Prop) (h : distinction «rabbi-yochanan-b-napacha» e f g) (k : g) : (participant «mareimar» = true ∧
     participant «ravina-unspecified» = true) ∧
    (¬(¬e ∧ ¬f) ∧ (¬e ∧ f)) := by
  refine ⟨by decide, ?_⟩
  unfold distinction at *
  grind

theorem separate (e g : Prop) (x : distinction «rabbi-yochanan-b-napacha» e True g) (y : distinction «rabbi-yochanan-b-napacha» e False g) : (participant «mareimar» = true ∧
     participant «ravina-unspecified» = true) ∧
    (e ∧ ¬g) := by
  refine ⟨by decide, ?_⟩
  unfold distinction at *
  grind

end Talmud.AuthorizationDateGap
