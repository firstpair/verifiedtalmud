import VerifiedTalmud.Catalog
/-! 76a:4–5. The flags mark a hot upper item and a hot lower item. For Rav the upper one prevails, for Shmuel the lower one. The mishna speaks of hot flour, so even for Shmuel, for whom the lower item prevails, the gravy is roasted by the flour’s heat and a handful must be removed. -/
namespace Talmud.GravyDrippedOnFlour
open Catalog

def paragraph4 : List String := ["תנן", "נטף", "מרוטבו", "על", "הסולת", "יקמוץ", "את", "מקומו", "קא", "סלקא", "דעתך", "בסולת", "צוננת", "בשלמא", "לרב", "דאמר", "עילאה", "גבר", "משום", "הכי", "יקמוץ", "את", "מקומו", "דמרתח", "לה", "לסולת", "דהדר", "הודרניה", "והדרא", "סולת", "ומרתחא", "ליה", "לדידיה", "וקא", "מטוי", "רוטב", "מחמת", "חמימותא", "דסולת", "ורחמנא", "אמר", "צלי", "אש", "ולא", "צלי", "מחמת", "דבר", "אחר"]
def paragraph5 : List String := ["אלא", "לשמואל", "דאמר", "תתאה", "גבר", "סולת", "כיון", "דצוננת", "היא", "אקורי", "קא", "מיקר", "ליה", "למה", "לי", "יקמוץ", "את", "מקומו", "(תסגי", "ליה", "ביטול", "את", "מקומו)", "א\"ר", "ירמיה", "אמר", "שמואל", "בסולת", "רותחת"]

def words : List String := paragraph4 ++ paragraph5
abbrev outcomeHot (p : Person) (upperHot lowerHot : Bool) : Bool := if p = «rav» then upperHot else lowerHot

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 13).take 3 = ["בשלמא", "לרב", "דאמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 48).take 3 = ["אלא", "לשמואל", "דאמר"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 72).take 3 = ["ירמיה", "אמר", "שמואל"]) else
  false

theorem textualCase (u l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 13).take 5 = ["בשלמא", "לרב", "דאמר", "עילאה", "גבר"]) ∧
    (outcomeHot «rav» true l = true ∧ outcomeHot «shmuel-(amora)» u false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases l <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 75).take 2 = ["בסולת", "רותחת"]) ∧
    (outcomeHot «shmuel-(amora)» u true = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.GravyDrippedOnFlour
