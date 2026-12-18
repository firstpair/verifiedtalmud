import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RampSalt
open Catalog
set_option autoImplicit false

def objection (p : Person) (b s : Prop) := p=«rav-aha-b-rava» ∧ (b ∨ (¬b ∧ s))

def attribution8 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "האי", "מלח", "ה\"ד", "אי", "דמבטליה", "קא", "מוסיף", "אבנין", "(וכתיב", "(דברי", "הימים", "א", "כח,", "יט)", "הכל", "בכתב", "מיד", "ה'", "עלי", "השכיל)"]

def participant (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((attribution8.drop 5).take 2 = ["לרב", "אשי"]) else
  false

theorem escape (b s : Prop) : (participant «rav-ashi» = true) ∧
    (¬ objection «rav-aha-b-rava» b s ↔ ¬b ∧ ¬s) := by
  refine ⟨by decide, ?_⟩
  unfold objection at *
  grind

theorem uniform (s : Prop) : (participant «rav-ashi» = true) ∧
    ((objection «rav-aha-b-rava» True s ∧ objection «rav-aha-b-rava» False s) ↔ s) := by
  refine ⟨by decide, ?_⟩
  unfold objection at *
  grind

end Talmud.RampSalt
