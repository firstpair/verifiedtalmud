import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LocalRumorPractices
open Catalog

/- SOURCE: Gittin 89a:15–17.
MODELING: Compare Rav Yosef's local reconciliation. The verdict concerns the contested rumor under discussion, not every report. -/

def localRule (p : Person) (sura : Prop) (nehardea : Prop) (suppress : Prop) := p=«rav-yosef-b-chiyya» ∧ (sura → suppress) ∧ (nehardea → ¬suppress)

def attribution15 : List String := ["א\"ל", "אביי", "לרב", "יוסף", "מבטלינן", "קלא", "או", "לא", "מבטלינן", "א\"ל", "מדאמר", "רב", "חסדא", "עד", "שישמעו", "מפי", "הכשרים", "ש\"מ", "מבטלינן", "קלא"]
def attribution16 : List String := ["א\"ל", "אדרבה", "מדאמר", "רב", "ששת", "אפי'", "מפי", "נשים", "הוי", "קול", "ש\"מ", "לא", "מבטלינן", "קלא"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution15.drop 1).take 1 = ["אביי"]) else
  if p = «rav-chisda» then decide ((attribution15.drop 11).take 2 = ["רב", "חסדא"]) else
  if p = «rav-sheshet» then decide ((attribution16.drop 3).take 2 = ["רב", "ששת"]) else
  false

theorem differentLocalities (sura : Prop) (nehardea : Prop) (suppress : Prop) : (participant «abaye» = true ∧
     participant «rav-chisda» = true ∧
     participant «rav-sheshet» = true) ∧
    (localRule «rav-yosef-b-chiyya» sura nehardea suppress → ¬(sura ∧ nehardea)) := by
  refine ⟨by decide, ?_⟩
  unfold localRule at *
  grind

theorem inferringTheSetting (sura : Prop) (nehardea : Prop) (suppress : Prop) : (participant «abaye» = true ∧
     participant «rav-chisda» = true ∧
     participant «rav-sheshet» = true) ∧
    (localRule «rav-yosef-b-chiyya» sura nehardea suppress → sura ∨ nehardea → (suppress ↔ sura) ∧ (¬suppress ↔ nehardea)) := by
  refine ⟨by decide, ?_⟩
  unfold localRule at *
  grind

end Talmud.LocalRumorPractices
