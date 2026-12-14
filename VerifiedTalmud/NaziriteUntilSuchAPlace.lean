import VerifiedTalmud.Catalog
/-! 8a:3–4. He is a nazirite for thirty days, a single term; otherwise the basket is viewed as full of mustard seeds and he is a nazirite all his life. One estimates the days of the journey: under thirty, he is a nazirite thirty days; otherwise for the number of days. -/
namespace Talmud.NaziriteUntilSuchAPlace
open Catalog

def paragraph3 : List String := ["הריני", "נזיר", "מלא", "הבית", "או", "מלא", "הקופה", "בודקין", "אותו", "אם", "אמר", "אחת", "גדולה", "נזרתי", "נזיר", "ל'", "יום", "ואם", "אמר", "סתם", "נזרתי", "רואין", "את", "הקופה", "כאילו", "היא", "מלאה", "חרדל", "ונזיר", "כל", "ימיו"]
def paragraph4 : List String := ["הריני", "נזיר", "מכאן", "עד", "מקום", "פלוני", "אומדין", "כמה", "ימים", "מכאן", "עד", "מקום", "פלוני", "אם", "פחות", "מל'", "יום", "נזיר", "ל'", "יום", "ואם", "לאו", "נזיר", "כמנין", "הימים"]

def words : List String := paragraph3 ++ paragraph4
abbrev term (days : Nat) : Nat := if days < 30 then 30 else days
abbrev basketTerms (oneLarge : Bool) (seeds : Nat) : Nat := if oneLarge then 1 else seeds

theorem textualCase  :
    ((words.drop 11).take 3 = ["אחת", "גדולה", "נזרתי"]) ∧
    (basketTerms true 1000 = 1 ∧ basketTerms false 1000 = 1000) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    ((words.drop 37).take 7 = ["אומדין", "כמה", "ימים", "מכאן", "עד", "מקום", "פלוני"]) ∧
    (term d ≥ 30 ∧ (30 ≤ d → term d = d)) := by
  refine ⟨by decide, ?_⟩
  unfold term
  split <;> omega

end Talmud.NaziriteUntilSuchAPlace
