import VerifiedTalmud.Catalog
/-! 69a:4–5. The flag says whether he has offspring. Why include. -/
namespace Talmud.WidowsAndDivorceesEat
open Catalog

def paragraph4 : List String := ["ואימא", "מי", "שיש", "לו", "אלמנות", "וגירושין", "בה", "כי", "לית", "ליה", "זרע", "קאכלה", "כי", "אית", "ליה", "זרע", "לא", "אכלה", "מי", "שאין", "לו", "אלמנות", "וגירושין", "בה", "אע\"ג", "דאית", "ליה", "זרע", "נמי", "תיכול"]
def paragraph5 : List String := ["אם", "כן", "רבויי", "לויה", "וישראלית", "למה", "לי"]

def words : List String := paragraph4 ++ paragraph5
abbrev eats4785 (seed : Bool) : Bool := !seed

theorem textualCase  :
    ((words.drop 7).take 11 = ["כי", "לית", "ליה", "זרע", "קאכלה", "כי", "אית", "ליה", "זרע", "לא", "אכלה"]) ∧
    (eats4785 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 7 = ["אם", "כן", "רבויי", "לויה", "וישראלית", "למה", "לי"]) ∧
    (eats4785 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WidowsAndDivorceesEat
