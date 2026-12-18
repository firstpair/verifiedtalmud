import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EggAndRadishSalting
open Catalog

/- SOURCE: Shabbat 108b:7.
MODELING: In a preparation involving these two foods, test whether any planned salting conflicts with the blanket teaching or the report from Abaye. Exclude dipping. -/

def broad (radish : Prop) (egg : Prop) := radish ∨ egg

def limited (p : Person) (radish : Prop) := p=abaye ∧ radish

def attribution7 : List String := ["למאי", "עבדי", "לה", "א\"ר", "אבהו", "למורייסא", "תני", "רבי", "יהודה", "בר", "חביבא", "אין", "מולחין", "צנון", "וביצה", "בשבת", "רב", "חזקיה", "משמיה", "דאביי", "אמר", "צנון", "אסור", "וביצה", "מותרת", "אמר", "רב", "נחמן", "מריש", "הוה", "מלחנא", "פוגלא", "אמינא", "אפסודי", "קא", "מפסידנא", "ליה", "דאמר", "שמואל", "פוגלא", "חורפי", "מעלי", "כיון", "דשמענא", "להא", "דכי", "אתא", "עולא", "ואמר", "במערבא", "מלחי", "כישרי", "כישרי", "ממלח", "לא", "מלחנא", "טבולי", "ודאי", "מטבילנא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution7.drop 4).take 1 = ["אבהו"]) else
  if p = «rav-yehudah-b-haviva» then decide ((attribution7.drop 7).take 4 = ["רבי", "יהודה", "בר", "חביבא"]) else
  if p = «rav-hizkiya-reporting-abaye» then decide ((attribution7.drop 16).take 2 = ["רב", "חזקיה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((attribution7.drop 26).take 2 = ["רב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((attribution7.drop 38).take 1 = ["שמואל"]) else
  if p = «ulla» then decide ((attribution7.drop 47).take 1 = ["עולא"]) else
  false

theorem differentPreparation (radish : Prop) (egg : Prop) : (participant «rabbi-abahu» = true ∧
     participant «rav-yehudah-b-haviva» = true ∧
     participant «rav-hizkiya-reporting-abaye» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «ulla» = true) ∧
    (broad radish egg ∧ ¬limited abaye radish ↔ egg ∧ ¬radish) := by
  refine ⟨by decide, ?_⟩
  unfold broad limited at *
  grind

theorem combinationEffect (radish : Prop) : (participant «rabbi-abahu» = true ∧
     participant «rav-yehudah-b-haviva» = true ∧
     participant «rav-hizkiya-reporting-abaye» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «ulla» = true) ∧
    (¬(broad radish True ↔ broad radish False) ↔ ¬limited abaye radish) := by
  refine ⟨by decide, ?_⟩
  unfold broad limited at *
  grind

end Talmud.EggAndRadishSalting
