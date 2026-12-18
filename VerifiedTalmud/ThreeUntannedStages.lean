import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ThreeUntannedStages
open Catalog

/- SOURCE: Shabbat 79a:8–9.
MODELING: Compare the three hide descriptions transmitted in Ulla's name. Treat each as a complete processing profile. Do not compare the physically different minimum measures. -/

def raw (p : Person) (salt : Prop) (flour : Prop) (gall : Prop) := p=«ulla» ∧ ¬salt ∧ ¬flour ∧ ¬gall

def salted (salt : Prop) (flour : Prop) (gall : Prop) := salt ∧ ¬flour ∧ ¬gall

def third (salt : Prop) (flour : Prop) (gall : Prop) := salt ∧ flour ∧ ¬gall

def attribution8 : List String := ["ת\"ש", "דאמר", "רבי", "חייא", "בר", "אמי", "משמיה", "דעולא", "שלשה", "עורות", "הן", "מצה", "וחיפה", "ודיפתרא", "מצה", "כמשמעו", "דלא", "מליח", "ודלא", "קמיח", "ודלא", "עפיץ", "וכמה", "שיעורו", "תני", "רב", "שמואל", "בר", "רב", "יהודה", "כדי", "לצור", "בו", "משקולת", "קטנה", "וכמה", "אמר", "אביי", "ריבעא", "דריבעא", "דפומבדיתא"]

def participant (p : Person) : Bool :=
  if p = «rav-hiyya-b-ami» then decide ((attribution8.drop 2).take 4 = ["רבי", "חייא", "בר", "אמי"]) else
  if p = «rav-shmuel-b-yehudah» then decide ((attribution8.drop 25).take 5 = ["רב", "שמואל", "בר", "רב", "יהודה"]) else
  if p = «abaye» then decide ((attribution8.drop 37).take 1 = ["אביי"]) else
  false

theorem coverageOfProfiles (salt : Prop) (flour : Prop) (gall : Prop) : (participant «rav-hiyya-b-ami» = true ∧
     participant «rav-shmuel-b-yehudah» = true ∧
     participant «abaye» = true) ∧
    (raw «ulla» salt flour gall ∨ salted salt flour gall ∨ third salt flour gall ↔ ¬gall ∧ (flour → salt)) := by
  refine ⟨by decide, ?_⟩
  unfold raw salted third at *
  grind

theorem intermediateStage (salt : Prop) (flour : Prop) (gall : Prop) : (participant «rav-hiyya-b-ami» = true ∧
     participant «rav-shmuel-b-yehudah» = true ∧
     participant «abaye» = true) ∧
    (raw «ulla» salt flour gall ∨ salted salt flour gall ∨ third salt flour gall → (¬(salt ↔ flour) ↔ salted salt flour gall)) := by
  refine ⟨by decide, ?_⟩
  unfold raw salted third at *
  grind

end Talmud.ThreeUntannedStages
