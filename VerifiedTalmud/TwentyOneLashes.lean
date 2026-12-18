import VerifiedTalmud.Catalog
/-! 10b:1. The flag says whether he remains alive after it. He must remain “your brother” after the flogging, which death would prevent. -/
namespace Talmud.TwentyOneLashes
open Catalog

def words : List String := ["למחייה", "עשרים", "וחדא", "וכי", "מיית", "בהך", "חדא", "לימות", "דהא", "כי", "מחית", "אגבא", "דחייא", "קא", "מחית", "אמר", "ליה", "אמר", "קרא", "(דברים", "כה,", "ג)", "ונקלה", "אחיך", "לעיניך", "אחר", "שלקה", "אחיך", "בעינא", "וליכא:"]

abbrev brother2552 (alive : Bool) : Bool := alive

theorem textualCase  :
    ((words.drop 0).take 3 = ["למחייה", "עשרים", "וחדא"]) ∧
    (brother2552 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 5 = ["אחר", "שלקה", "אחיך", "בעינא", "וליכא:"]) ∧
    (brother2552 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwentyOneLashes
