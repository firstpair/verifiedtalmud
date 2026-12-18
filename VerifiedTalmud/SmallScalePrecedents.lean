import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SmallScalePrecedents
open Catalog

/- SOURCE: Shabbat 102b:2–3.
MODELING: Read Abaye's objection to storing needles and the subsequent objection to frugal equipment as independent screens on proposed examples. Repair denotes the separate board precedent. -/

def needle (p : Person) (rust : Prop) := p=abaye ∧ ¬rust

def stove (scarcity : Prop) := scarcity

def remaining (rust : Prop) (scarcity : Prop) (repair : Prop) := ¬rust ∨ scarcity ∨ repair

def attribution2 : List String := ["גמ׳", "כל", "שהוא", "למאי", "חזיא", "א\"ר", "ירמיה", "שכן", "עני", "חופר", "גומא", "להצניע", "בה", "פרוטותיו", "דכוותה", "גבי", "משכן", "שכן", "תופרי", "יריעות", "חופרין", "גומא", "להצניע", "בה", "מחטיהן", "אביי", "אמר", "כיון", "דמשתכי", "לא", "עבדי", "הכי", "אלא", "שכן", "עני", "עושה", "פיטפוטי", "כירה", "קטנה", "לשפות", "עליה", "קדירה", "קטנה", "דכוותה", "גבי", "משכן", "מבשלי", "סמנין", "לצבוע", "יריעות", "שחסרה", "מלאכתן", "עושין", "פיטפוטי", "כירה", "קטנה", "לשפות", "עליה", "יורה", "קטנה"]
def attribution3 : List String := ["רב", "אחא", "בר", "יעקב", "אמר", "אין", "עניות", "במקום", "עשירות", "אלא", "שכן", "בעה\"ב", "שיש", "לו", "נקב", "בבירתו", "וסותמו", "דכוותה", "גבי", "משכן", "שכן", "קרש", "שנפלה", "בו", "דרנא", "מטיף", "לתוכה", "אבר", "וסותמו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((attribution2.drop 5).take 2 = ["א\"ר", "ירמיה"]) else
  if p = «rav-aha-b-yaakov» then decide ((attribution3.drop 0).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem survivalOfRepair (rust : Prop) (scarcity : Prop) (repair : Prop) : (participant «rabbi-yirmeyah» = true ∧
     participant «rav-aha-b-yaakov» = true) ∧
    (¬needle abaye rust → ¬stove scarcity → (remaining rust scarcity repair ↔ repair)) := by
  refine ⟨by decide, ?_⟩
  unfold needle stove remaining at *
  grind

theorem exhaustionTest (rust : Prop) (scarcity : Prop) : (participant «rabbi-yirmeyah» = true ∧
     participant «rav-aha-b-yaakov» = true) ∧
    (remaining rust scarcity False ↔ needle abaye rust ∨ stove scarcity) := by
  refine ⟨by decide, ?_⟩
  unfold needle stove remaining at *
  grind

end Talmud.SmallScalePrecedents
