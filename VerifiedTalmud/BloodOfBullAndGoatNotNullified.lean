import VerifiedTalmud.Catalog
/-! 98b:8–9. The first flag says the ram is a novelty, the second that the blood of the bull and goat is available as a precedent. Those bloods are mixed together and do not nullify each other. The Hebrew names no person; the English supplies Rabbi Yehuda from context. The ram is a novelty, and no rule is derived from a novelty. -/
namespace Talmud.BloodOfBullAndGoatNotNullified
open Catalog

def paragraph8 : List String := ["וליגמר", "מיניה", "גלי", "רחמנא", "(ויקרא", "טז,", "יח)", "ולקח", "מדם", "הפר", "ומדם", "השעיר", "תרוייהו", "בהדי", "הדדי", "נינהו", "ולא", "בטלי"]
def paragraph9 : List String := ["ומאי", "חזית", "דגמרי'", "מהאיך", "ליגמר", "מהאי", "חדוש", "הוא", "ומחדוש", "לא", "גמרינן"]

def words : List String := paragraph8 ++ paragraph9
abbrev derivesNullification (ramIsNovelty bloodsAvailable : Bool) : Bool := !ramIsNovelty && !bloodsAvailable

theorem textualCase (n : Bool) :
    ((words.drop 12).take 6 = ["תרוייהו", "בהדי", "הדדי", "נינהו", "ולא", "בטלי"]) ∧
    (derivesNullification n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (b : Bool) :
    ((words.drop 24).take 5 = ["חדוש", "הוא", "ומחדוש", "לא", "גמרינן"]) ∧
    (derivesNullification true b = false ∧ derivesNullification false false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BloodOfBullAndGoatNotNullified
