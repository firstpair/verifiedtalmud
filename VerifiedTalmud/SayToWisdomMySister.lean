import VerifiedTalmud.Catalog
/-! 30b:1. Wisdom, my sister. Arrows in a warrior’s hand. -/
namespace Talmud.SayToWisdomMySister
open Catalog

def words : List String := ["(משלי", "ז,", "ד)", "אמור", "לחכמה", "אחותי", "את", "וגו'", "ואומר", "(משלי", "ז,", "ג)", "קשרם", "על", "אצבעותיך", "כתבם", "על", "לוח", "לבך", "ואומר", "(תהלים", "קכז,", "ד)", "כחצים", "ביד", "גבור", "כן", "בני", "הנעורים", "ואומר", "(תהלים", "קכ,", "ד)", "חצי", "גבור", "שנונים", "ואומר", "(תהלים", "מה,", "ו)", "חציך", "שנונים", "עמים", "תחתיך", "יפלו", "ואומר", "(תהלים", "קכז,", "ה)", "אשרי", "הגבר", "אשר", "מלא", "את", "אשפתו", "מהם", "לא", "יבושו", "כי", "ידברו", "את", "אויבים", "בשער"]

abbrev verses3735 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 5 = ["אמור", "לחכמה", "אחותי", "את", "וגו'"]) ∧
    (verses3735 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 6 = ["כחצים", "ביד", "גבור", "כן", "בני", "הנעורים"]) ∧
    (verses3735 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SayToWisdomMySister
