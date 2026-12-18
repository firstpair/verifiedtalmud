import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WineKinds
open Catalog

/- SOURCE: Avodah Zarah 74a:9–10.
MODELING: Test applying the sale rule that excludes the forbidden value. Distinguish barrels among barrels from blended liquids. -/

def wineKinds (p : Person) (barrels : Prop) (liquid : Prop) :=
 (p=rav ∧ (barrels)) ∨ (p=«shmuel-(amora)» ∧ (barrels ∨ liquid))

def attribution9 : List String := ["מתני׳", "יין", "נסך", "שנפל", "לבור", "כולו", "אסור", "בהנאה", "רשב\"ג", "אומר", "ימכר", "כולו", "לעובד", "כוכבים", "חוץ", "מדמי", "יי\"נ", "שבו:"]
def attribution10 : List String := ["גמ׳", "אמר", "רב", "הלכה", "כרשב\"ג", "חבית", "בחביות", "אבל", "לא", "יין", "ביין", "ושמואל", "אמר", "אפי'", "יין", "ביין", "וכן", "אמר", "רבב\"ח", "א\"ר", "יוחנן", "אפי'", "יין", "ביין", "וכן", "א\"ר", "שמואל", "בר", "נתן", "א\"ר", "חנינא", "אפי'", "יין", "ביין", "וכן", "א\"ר", "נחמן", "אמר", "רבה", "בר", "אבוה", "אפי'", "יין", "ביין"]

def participant (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution9.drop 8).take 1 = ["רשב\"ג"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((attribution10.drop 18).take 1 = ["רבב\"ח"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution10.drop 19).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rebbi-samuel-b-natan» then decide ((attribution10.drop 26).take 3 = ["שמואל", "בר", "נתן"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution10.drop 29).take 2 = ["א\"ר", "חנינא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((attribution10.drop 35).take 2 = ["א\"ר", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((attribution10.drop 38).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem contrast (barrels : Prop) (liquid : Prop) : (participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-samuel-b-natan» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «rabbah-b-avuha» = true) ∧
    (wineKinds «shmuel-(amora)» barrels liquid ∧ ¬wineKinds rav barrels liquid ↔ liquid ∧ ¬barrels) := by
  refine ⟨by decide, ?_⟩
  have ne : rav ≠ «shmuel-(amora)» := by decide
  unfold wineKinds; grind

theorem intersection (barrels : Prop) (liquid : Prop) : (participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-samuel-b-natan» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rav-nachman-b-yaakov» = true ∧
     participant «rabbah-b-avuha» = true) ∧
    (wineKinds rav barrels liquid ∧ wineKinds «shmuel-(amora)» barrels liquid ↔ barrels) := by
  refine ⟨by decide, ?_⟩
  have ne : rav ≠ «shmuel-(amora)» := by decide
  unfold wineKinds; grind

end Talmud.WineKinds
