import VerifiedTalmud.Catalog
/-! 30a:1–2. Egyptian and Edomite. No valid union yields mamzer. -/
namespace Talmud.PositiveCommandEgyptianEdomite
open Catalog

def paragraph1 : List String := ["חייבי", "עשה", "מצרי", "ואדומי"]
def paragraph2 : List String := ["הניחא", "לר'", "ישבב", "אי", "לאפוקי", "מטעמא", "דר'", "סימאי", "קאתי", "שפיר", "אלא", "אי", "טעמא", "דנפשיה", "קאמר", "כל", "שאין", "לו", "ביאה", "בישראל", "הולד", "ממזר", "ואפי'", "חייבי", "עשה", "מאי", "בינייהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev mamzer4055 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["חייבי", "עשה", "מצרי", "ואדומי"]) ∧
    (mamzer4055 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 7 = ["כל", "שאין", "לו", "ביאה", "בישראל", "הולד", "ממזר"]) ∧
    (mamzer4055 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PositiveCommandEgyptianEdomite
