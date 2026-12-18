import VerifiedTalmud.Catalog
/-! 57a:1–2. The flag says whether so returned. From his house. -/
namespace Talmud.StolenFromTheFindersHouse
open Catalog

def paragraph1 : List String := ["החזירה", "למקום", "שיראנה", "אינו", "חייב", "לטפל", "בה", "נגנבה", "או", "אבדה", "חייב", "באחריותה"]
def paragraph2 : List String := ["מאי", "נגנבה", "או", "אבדה", "לאו", "נגנבה", "מביתו", "ואבדה", "מביתו"]

def words : List String := paragraph1 ++ paragraph2
abbrev liable3154 (returnedVisibly : Bool) : Bool := !returnedVisibly

theorem textualCase  :
    ((words.drop 0).take 7 = ["החזירה", "למקום", "שיראנה", "אינו", "חייב", "לטפל", "בה"]) ∧
    (liable3154 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 9 = ["מאי", "נגנבה", "או", "אבדה", "לאו", "נגנבה", "מביתו", "ואבדה", "מביתו"]) ∧
    (liable3154 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StolenFromTheFindersHouse
