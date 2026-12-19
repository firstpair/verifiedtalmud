import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 59b:1, 59b:4. In the discussion of rain-induced growth, retain the exempt principal and apply the new condition to the addition. Rabban Shimon ben Gamliel’s formulation prompts a question about attribution of the whole mishnah. In Rabbi Ḥanina Tirta’a’s report from Rabbi Yannai, permitted growth exceeds the original teruma. In common units this means strictly more than half the combined quantity. -/
namespace Talmud.OnionGrowthAndObligation
open Catalog

def paragraph1 : List String := ["אם", "היו", "עלין", "שלהן", "שחורין", "אסורין", "הוריקו", "מותרין", "וכי", "שחורין", "אמאי", "אסורין", "לימא", "היתר", "שבהן", "להיכן", "הלך", "א\"ל", "מי", "סברת", "על", "עיקר", "קתני", "אתוספת", "קתני", "אסורין", "אי", "הכי", "מאי", "אתא", "רשב\"ג", "למימר", "דתניא", "רשב\"ג", "אומר", "הגדל", "בחיוב", "חייב", "הגדל", "בפטור", "פטור", "תנא", "קמא", "נמי", "הכי", "אמר"]
def paragraph4 : List String := ["גופא", "א\"ר", "חנינא", "תירתאה", "א\"ר", "ינאי", "בצל", "של", "תרומה", "שנטעו", "ורבו", "גידוליו", "על", "עיקרו", "מותר", "למימרא", "דגידולי"]

def words : List String := paragraph1 ++ paragraph4
def context59ap8 : List String := ["גופא", "אמר", "רבי", "יוחנן", "ליטרא", "בצלים", "שתיקנה", "וזרעה", "מתעשרת", "לפי", "כולה", "יתיב", "רבה", "וקאמר", "להא", "שמעתא", "אמר", "ליה", "רב", "חסדא", "מאן", "צאית", "לך", "ולר'", "יוחנן", "רבך", "היתר", "שבהן", "להיכן", "הלך", "אמר", "ליה", "מי", "לא", "תנן", "דכוותה", "בצלים", "שירדו", "עליהם", "גשמים", "וצימחו"]
def context59bp1 : List String := ["אם", "היו", "עלין", "שלהן", "שחורין", "אסורין", "הוריקו", "מותרין", "וכי", "שחורין", "אמאי", "אסורין", "לימא", "היתר", "שבהן", "להיכן", "הלך", "א\"ל", "מי", "סברת", "על", "עיקר", "קתני", "אתוספת", "קתני", "אסורין", "אי", "הכי", "מאי", "אתא", "רשב\"ג", "למימר", "דתניא", "רשב\"ג", "אומר", "הגדל", "בחיוב", "חייב", "הגדל", "בפטור", "פטור", "תנא", "קמא", "נמי", "הכי", "אמר"]
def context59bp4 : List String := ["גופא", "א\"ר", "חנינא", "תירתאה", "א\"ר", "ינאי", "בצל", "של", "תרומה", "שנטעו", "ורבו", "גידוליו", "על", "עיקרו", "מותר", "למימרא", "דגידולי"]
def separateParts (base newPart : Bool) := (base,newPart)
def majority (base growth : Nat) := decide (base < growth)
def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context59bp1.drop 32).take 3 = ["דתניא", "רשב\"ג", "אומר"]) else
  if p = «rabbi-hanina-tirta» then decide ((context59bp4.drop 1).take 3 = ["א\"ר", "חנינא", "תירתאה"]) else
  if p = «rabbi-yannai» then decide ((context59bp4.drop 4).take 2 = ["א\"ר", "ינאי"]) else
  false

theorem addedPortion (liable : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 23).take 3 = ["אתוספת", "קתני", "אסורין"] ∧
     (words.drop 35).take 6 = ["הגדל", "בחיוב", "חייב", "הגדל", "בפטור", "פטור"]) ∧
    (((context59ap8.drop 36).take 5 = ["בצלים", "שירדו", "עליהם", "גשמים", "וצימחו"]) ∧ (separateParts false liable = (false,liable) ∧ (separateParts false liable).1 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases liable <;> decide

theorem plantedOnion (b g : Nat) :
    (inPassage «rabbi-hanina-tirta» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 52).take 9 = ["בצל", "של", "תרומה", "שנטעו", "ורבו", "גידוליו", "על", "עיקרו", "מותר"]) ∧
    (majority b g = true ↔ b + g < 2*g) := by
  refine ⟨by decide, ?_⟩
  simp [majority]
  omega

end Talmud.OnionGrowthAndObligation
