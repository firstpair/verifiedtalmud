import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OngoingVoiceReading
open Catalog
set_option autoImplicit false

def interpretation (p : Person) (v s c : Prop) := p=«rebbi-samuel-b-immi» ∧ (v ∧ (s → (c ↔ v)))

def attribution12 : List String := ["(בראשית", "לח,", "כו)", "ולא", "יסף", "עוד", "לדעתה", "אמר", "שמואל", "סבא", "חמוה", "דרב", "שמואל", "בר", "אמי", "משמיה", "דרב", "שמואל", "בר", "אמי", "כיון", "שידעה", "שוב", "לא", "פסק", "ממנה", "כתיב", "הכא", "ולא", "יסף", "עוד", "לדעתה", "וכתיב", "התם", "(דברים", "ה,", "יט)", "קול", "גדול", "ולא", "יסף"]

def participant (p : Person) : Bool :=
  if p = «shmuel-elder-father-in-law-of-shmuel-bar-ami» then decide ((attribution12.drop 8).take 2 = ["שמואל", "סבא"]) else
  if p = «judah» then decide ((attribution12.drop 20).take 2 = ["כיון", "שידעה"]) else
  if p = «tamar» then decide ((attribution12.drop 6).take 2 = ["לדעתה", "אמר"]) else
  false

theorem bridge (v s c : Prop) (x : interpretation «rebbi-samuel-b-immi» v s c) (h : ¬c) : (participant «shmuel-elder-father-in-law-of-shmuel-bar-ami» = true ∧
     participant «judah» = true ∧
     participant «tamar» = true) ∧
    (¬s ∧ interpretation «rebbi-samuel-b-immi» v False True) := by
  refine ⟨by decide, ?_⟩
  unfold interpretation at *
  grind

theorem needed (s : Prop) : (participant «shmuel-elder-father-in-law-of-shmuel-bar-ami» = true ∧
     participant «judah» = true ∧
     participant «tamar» = true) ∧
    ((interpretation «rebbi-samuel-b-immi» True s False ∨ ¬(interpretation «rebbi-samuel-b-immi» True s True)) ↔ ¬s) := by
  refine ⟨by decide, ?_⟩
  unfold interpretation at *
  grind

end Talmud.OngoingVoiceReading
