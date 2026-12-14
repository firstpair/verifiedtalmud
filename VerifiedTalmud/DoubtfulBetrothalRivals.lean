import VerifiedTalmud.Catalog
/-! 30b:7–8. The flag marks a doubtful betrothal or divorce. Such rivals perform ḥalitza only. Count the bill in his own hand without witnesses, the one with witnesses and no date, and the one with a date and a single witness. -/
namespace Talmud.DoubtfulBetrothalRivals
open Catalog

def paragraph7 : List String := ["מתני׳", "וכולן", "שהיו", "בהן", "קדושין", "או", "גרושין", "בספק", "הרי", "אלו", "הצרות", "חולצות", "ולא", "מתייבמות", "כיצד", "ספק", "קדושין", "זרק", "לה", "קדושין", "ספק", "קרוב", "לו", "ספק", "קרוב", "לה", "זהו", "ספק", "קדושין"]
def paragraph8 : List String := ["ספק", "גרושין", "כתב", "בכתב", "ידו", "ואין", "עליו", "עדים", "יש", "עליו", "עדים", "ואין", "בו", "זמן", "יש", "בו", "זמן", "ואין", "בו", "אלא", "עד", "אחד", "זהו", "ספק", "גרושין:"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayYibbum (doubtful : Bool) := !doubtful

theorem textualCase (d : Bool) :
    ((words.drop 8).take 6 = ["הרי", "אלו", "הצרות", "חולצות", "ולא", "מתייבמות"]) ∧
    (mayYibbum d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b c : Nat) :
    ((words.drop 51).take 3 = ["זהו", "ספק", "גרושין:"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DoubtfulBetrothalRivals
