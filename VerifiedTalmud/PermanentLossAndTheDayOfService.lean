import VerifiedTalmud.Catalog
/-! 42b:1–2. None means the day-based rule is inapplicable. It does not mean that compensation is zero. Use the recoverable hand injury for the temporary case. The two Boolean values distinguish the two days of service. -/
namespace Talmud.PermanentLossAndTheDayOfService
open Catalog

def paragraph1 : List String := ["וחצי", "כופר", "ליורשיו", "אמאי", "הכי", "נמי", "לימא", "יום", "של", "רבו", "לרבו", "יום", "של", "עצמו", "לעצמו", "שאני", "הכא", "דקא", "כליא", "קרנא"]
def paragraph2 : List String := ["ואלא", "ה\"ד", "דלא", "קא", "כליא", "קרנא", "כגון", "שהכהו", "על", "ידו", "וצמתה", "ידו", "וסופה", "לחזור"]

def words : List String := paragraph1 ++ paragraph2
abbrev byDay (permanent mastersDay : Bool) : Option Bool := if permanent then none else some mastersDay

theorem textualCase (d : Bool) :
    ((words.drop 7).take 8 = ["יום", "של", "רבו", "לרבו", "יום", "של", "עצמו", "לעצמו"] ∧
     (words.drop 15).take 5 = ["שאני", "הכא", "דקא", "כליא", "קרנא"]) ∧
    (byDay true d = none) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    ((words.drop 22).take 4 = ["דלא", "קא", "כליא", "קרנא"] ∧
     (words.drop 32).take 2 = ["וסופה", "לחזור"]) ∧
    (byDay p true ≠ byDay p false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PermanentLossAndTheDayOfService
