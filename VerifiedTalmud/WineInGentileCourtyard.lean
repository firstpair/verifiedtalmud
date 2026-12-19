import VerifiedTalmud.Catalog
/-! 61a:8. Permitted. Still. -/
namespace Talmud.WineInGentileCourtyard
open Catalog

def words : List String := ["ת\"ר", "אחד", "הלוקח", "ואחד", "השוכר", "בית", "בחצירו", "של", "עובד", "כוכבים", "ומילאהו", "יין", "וישראל", "דר", "באותה", "חצר", "מותר", "ואף", "על", "פי", "שאין", "מפתח", "וחותם", "בידו"]

abbrev permitted5128 : Bool := true

theorem textualCase  :
    ((words.drop 12).take 5 = ["וישראל", "דר", "באותה", "חצר", "מותר"]) ∧
    (permitted5128 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 7 = ["ואף", "על", "פי", "שאין", "מפתח", "וחותם", "בידו"]) ∧
    (permitted5128 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineInGentileCourtyard
