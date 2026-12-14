import VerifiedTalmud.Catalog
/-! 78a:5. The first flag says the item is the donkey’s gear (saddle, blanket), the second that he said “it and all that is on it”. The gear is sold; a sack is not. When he says “it and all that is on it”, everything is sold. -/
namespace Talmud.DonkeyWithItsGear
open Catalog

def words : List String := ["מיתיבי", "חמור", "וכליו", "אני", "מוכר", "לך", "ה\"ז", "מכר", "את", "האוכף", "ואת", "המרדעת", "ואת", "הקילקלי", "ואת", "החבק", "אבל", "לא", "מכר", "שק", "ודיסקיא", "וכומני", "ובזמן", "שאמר", "לו", "היא", "וכל", "מה", "שעליה", "הרי", "כולן", "מכורין", "טעמא", "דא\"ל", "חמור", "וכליו", "הוא", "דקני", "אוכף", "ומרדעת", "הא", "לא", "א\"ל", "הכי", "לא"]

abbrev sold (isGear saidAllOnIt : Bool) : Bool := isGear || saidAllOnIt

theorem textualCase  :
    ((words.drop 7).take 5 = ["מכר", "את", "האוכף", "ואת", "המרדעת"]) ∧
    (sold true false = true ∧ sold false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 22).take 10 = ["ובזמן", "שאמר", "לו", "היא", "וכל", "מה", "שעליה", "הרי", "כולן", "מכורין"]) ∧
    (sold a b = false ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DonkeyWithItsGear
