import VerifiedTalmud.Catalog
/-! 7a:5. You darken me. Does not stand. -/
namespace Talmud.OldWallNewTopDoesNotStand
open Catalog

def words : List String := ["ההוא", "גברא", "דהוה", "בני", "אשיתא", "אחורי", "כווי", "דחבריה", "אמר", "ליה", "קא", "מאפלת", "עלי", "אמר", "ליה", "סכרנא", "לך", "הכא", "ועבידנא", "לך", "כווי", "לעיל", "מאשיתאי", "אמר", "ליה", "קא", "מרעת", "ליה", "לאשיתאי", "אמר", "ליה", "סתרנא", "לך", "לאשיתך", "עד", "דוכתא", "דכווי", "ובנינא", "לה", "ועבידנא", "לך", "כווי", "בבנינא", "לעיל", "מאשיתאי", "אמר", "ליה", "אשיתא", "מתתאה", "עתיקא", "ומלעיל", "חדתא", "לא", "קיימא"]

abbrev stands4417 : Bool := false

theorem textualCase  :
    ((words.drop 8).take 5 = ["אמר", "ליה", "קא", "מאפלת", "עלי"]) ∧
    (stands4417 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 47).take 7 = ["אשיתא", "מתתאה", "עתיקא", "ומלעיל", "חדתא", "לא", "קיימא"]) ∧
    (stands4417 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OldWallNewTopDoesNotStand
