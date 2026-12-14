import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8b:17–18. Rabbi Zeira teaches that it may not. The first flag marks blood of a domestic animal mixed with that of a beast or bird, the second a covering done with one thrust of the spade. If one thrust of the spade suffices, covering is permitted. -/
namespace Talmud.MixedBloodOneThrust
open Catalog

def paragraph17 : List String := ["תני", "רבי", "זירא", "לא", "כוי", "בלבד", "אמרו", "אלא", "אפילו", "שחט", "בהמה", "חיה", "ועוף", "ונתערבו", "דמן", "זה", "בזה", "אסור", "לכסותו", "ביום", "טוב"]
def paragraph18 : List String := ["אמר", "רבי", "יוסי", "בר", "יאסיניאה", "לא", "שנו", "אלא", "שאין", "יכול", "לכסותו", "בדקירה", "אחת", "אבל", "יכול", "לכסותו", "בדקירה", "אחת", "מותר"]

def words : List String := paragraph17 ++ paragraph18
abbrev forbiddenToCover (mixed oneThrust : Bool) := mixed && !oneThrust

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["תני", "רבי", "זירא"]) else
  if p = «rabbi-yosei-b-yasinia» then decide ((words.drop 22).take 4 = ["רבי", "יוסי", "בר", "יאסיניאה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yosei-b-yasinia» = true ∧
     (words.drop 13).take 8 = ["ונתערבו", "דמן", "זה", "בזה", "אסור", "לכסותו", "ביום", "טוב"]) ∧
    (forbiddenToCover true false = true ∧ forbiddenToCover false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (m t : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yosei-b-yasinia» = true ∧
     (words.drop 34).take 6 = ["אבל", "יכול", "לכסותו", "בדקירה", "אחת", "מותר"]) ∧
    (forbiddenToCover m true = false ∧ (forbiddenToCover m t = true ↔ (m = true ∧ t = false))) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases t <;> decide

end Talmud.MixedBloodOneThrust
