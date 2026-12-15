import VerifiedTalmud.Catalog
/-! 44a:4–6. Assume the movable item is beyond recovery after transfer to a buyer. Land remains recoverable. Test Abaye’s wording objection with warranty left independent. Either value can disagree with the computed recovery for movables. -/
namespace Talmud.AbayesObjectionToRecoveryLanguage
open Catalog

def paragraph4 : List String := ["ולוקמה", "ביורש"]
def paragraph5 : List String := ["הניחא", "למאן", "דאמר", "רשות", "יורש", "לאו", "כרשות", "לוקח", "דמי", "שפיר", "אלא", "למאן", "דאמר", "רשות", "יורש", "כרשות", "לוקח", "דמי", "מאי", "איכא", "למימר"]
def paragraph6 : List String := ["ועוד", "קשיא", "ליה", "לאביי", "מפני", "שאחריותו", "עליו", "ואין", "אחריותו", "עליו", "מפני", "שהיא", "חוזרת", "לו", "ואינה", "חוזרת", "לו", "מיבעי", "ליה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev recover (field likeBuyer : Bool) := field || !likeBuyer
abbrev distinguish (likeBuyer : Bool) := recover true likeBuyer ≠ recover false likeBuyer

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 26).take 1 = ["לאביי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 2 = ["ולוקמה", "ביורש"] ∧
     (words.drop 5).take 7 = ["רשות", "יורש", "לאו", "כרשות", "לוקח", "דמי", "שפיר"]) ∧
    (distinguish b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (warranty : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 23).take 4 = ["ועוד", "קשיא", "ליה", "לאביי"] ∧
     (words.drop 33).take 9 = ["מפני", "שהיא", "חוזרת", "לו", "ואינה", "חוזרת", "לו", "מיבעי", "ליה"]) ∧
    (∃ b : Bool, recover false b ≠ warranty) := by
  refine ⟨by decide, ?_⟩
  cases warranty <;> decide

end Talmud.AbayesObjectionToRecoveryLanguage
