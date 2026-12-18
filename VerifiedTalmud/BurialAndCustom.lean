import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BurialAndCustom
open Catalog

/- SOURCE: Sanhedrin 46b:10–12.
MODELING: In the proposed replies to Shapur distinguish proof from practice and proof from a command. Custom is the suggested common alternative for both examples. Do not attribute an answer to the silent respondent. -/

def question (p : Person) (duty : Prop) (custom : Prop) (patriarchs : Prop) := p=«king-shapur» ∧ (patriarchs → duty ∨ custom)

def second (p : Person) (duty : Prop) (custom : Prop) (mosesCase : Prop) := p=«moses» ∧ (mosesCase → duty ∨ custom)

def attribution10 : List String := ["א\"ל", "שבור", "מלכא", "לרב", "חמא", "קבורה", "מה\"ת", "מניין", "אישתיק", "ולא", "א\"ל", "ולא", "מידי", "אמר", "רב", "אחא", "בר", "יעקב", "אימסר", "עלמא", "בידא", "דטפשאי", "דאיבעי", "ליה", "למימר", "כי", "קבור"]

def participant (p : Person) : Bool :=
  if p = «rav-hama» then decide ((attribution10.drop 3).take 2 = ["לרב", "חמא"]) else
  if p = «rav-aha-b-yaakov» then decide ((attribution10.drop 14).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem sharedAlternative  : (participant «rav-hama» = true ∧
     participant «rav-aha-b-yaakov» = true) ∧
    (question «king-shapur» False True True ∧ second «moses» False True True) := by
  refine ⟨by decide, ?_⟩
  unfold question second at *
  grind

theorem whatFurtherEvidenceMustDo (duty : Prop) (custom : Prop) (patriarchs : Prop) (mosesCase : Prop) : (participant «rav-hama» = true ∧
     participant «rav-aha-b-yaakov» = true) ∧
    (question «king-shapur» duty custom patriarchs → second «moses» duty custom mosesCase → ¬custom → (patriarchs ∨ mosesCase) → duty) := by
  refine ⟨by decide, ?_⟩
  unfold question second at *
  grind

end Talmud.BurialAndCustom
