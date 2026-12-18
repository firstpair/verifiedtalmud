import VerifiedTalmud.Catalog
/-! 38b:1. The flag says whether the animal is kosher. Its body is his. -/
namespace Talmud.UncleanAnimalBodyIsHis
open Catalog

def words : List String := ["נפשה", "וגופה", "לשמים", "אמרו", "לו", "אף", "הטמאה", "נפשה", "לשמים", "וגופה", "שלו", "שאם", "ירצה", "הרי", "הוא", "מוכרה", "לנוכרים", "או", "מאכילה", "לכלבים:"]

abbrev ownsBody3099 (kosher : Bool) : Bool := !kosher

theorem textualCase  :
    ((words.drop 0).take 3 = ["נפשה", "וגופה", "לשמים"]) ∧
    (ownsBody3099 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 6 = ["אף", "הטמאה", "נפשה", "לשמים", "וגופה", "שלו"]) ∧
    (ownsBody3099 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UncleanAnimalBodyIsHis
