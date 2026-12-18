import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AgreementOrPreference
open Catalog

/- SOURCE: Berakhot 33b:10–12.
MODELING: Contrast Rabbi Yohanan's agreement report with Rabbi Hiyya bar Abba's more modest preference. Model agreement as preference plus absence of opposition, leaving opposition unsettled by preference alone. -/

def agreement (p : Person) (preferred : Prop) (unanimous : Prop) := p=«rabbi-yochanan-b-napacha» ∧ unanimous ∧ preferred

def appearance (p : Person) (preferred : Prop) := p=«rabbi-chiyya-b-abba» ∧ preferred

def account (unanimous : Prop) (opposition : Prop) := unanimous ↔ ¬opposition

def attribution10 : List String := ["דאתמר", "ר'", "יצחק", "בר", "אבדימי", "אמר", "משום", "רבינו", "הלכה", "ואמרי", "לה", "מטין"]
def attribution12 : List String := ["אמר", "ר'", "זירא", "נקוט", "דרבי", "חייא", "בר", "אבא", "בידך", "דדייק", "וגמר", "שמעתא", "מפומא", "דמרה", "שפיר", "כרחבא", "דפומבדיתא"]

def participant (p : Person) : Bool :=
  if p = «rav-yitzhak-b-avudimi» then decide ((attribution10.drop 1).take 4 = ["ר'", "יצחק", "בר", "אבדימי"]) else
  if p = «rav» then decide ((attribution10.drop 7).take 1 = ["רבינו"]) else
  if p = «rav-zera» then decide ((attribution12.drop 1).take 2 = ["ר'", "זירא"]) else
  if p = «rahava» then decide ((attribution12.drop 15).take 1 = ["כרחבא"]) else
  false

theorem discriminatingEvidence (preferred : Prop) (unanimous : Prop) (opposition : Prop) : (participant «rav-yitzhak-b-avudimi» = true ∧
     participant «rav» = true ∧
     participant «rav-zera» = true ∧
     participant «rahava» = true) ∧
    (account unanimous opposition → appearance «rabbi-chiyya-b-abba» preferred → (¬agreement «rabbi-yochanan-b-napacha» preferred unanimous ↔ opposition)) := by
  refine ⟨by decide, ?_⟩
  unfold agreement appearance account at *
  grind

theorem strongerConclusion (preferred : Prop) (unanimous : Prop) (opposition : Prop) : (participant «rav-yitzhak-b-avudimi» = true ∧
     participant «rav» = true ∧
     participant «rav-zera» = true ∧
     participant «rahava» = true) ∧
    (account unanimous opposition → (agreement «rabbi-yochanan-b-napacha» preferred unanimous ↔ appearance «rabbi-chiyya-b-abba» preferred ∧ ¬opposition) ∧ (appearance «rabbi-chiyya-b-abba» True ∧ ¬agreement «rabbi-yochanan-b-napacha» True False)) := by
  refine ⟨by decide, ?_⟩
  unfold agreement appearance account at *
  grind

end Talmud.AgreementOrPreference
