import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FitToBring
open Catalog
set_option autoImplicit false

def eligibility (p : Person) (b f l : Prop) := p=«rav-yosef-b-chiyya» ∧ ((l → f) ∧ (f → b))

def attribution2 : List String := ["בעי", "מיניה", "אביי", "מרב", "יוסף", "היא", "חולין", "וולדה", "שלמים", "ושחטה", "בחוץ", "מהו", "מי", "מחייב", "עליה", "משום", "שחוטי", "חוץ", "או", "לא"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution2.drop 0).take 3 = ["בעי", "מיניה", "אביי"]) else
  false

theorem unborn (b f l : Prop) (h : eligibility «rav-yosef-b-chiyya» b f l) (x : ¬b) : (participant «abaye» = true) ∧
    (¬f ∧ ¬l) := by
  refine ⟨by decide, ?_⟩
  unfold eligibility at *
  grind

theorem after (b : Prop) (x : b) : (participant «abaye» = true) ∧
    (eligibility «rav-yosef-b-chiyya» b False False ∧ eligibility «rav-yosef-b-chiyya» b True True) := by
  refine ⟨by decide, ?_⟩
  unfold eligibility at *
  grind

end Talmud.FitToBring
