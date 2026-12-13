import VerifiedTalmud.Catalog
/-! 51b:4. Both proposed tests explain the received case. The follow-up stands unresolved. -/
namespace Talmud.LaterDecay
open Catalog

def words : List String := ["אמר", "אביי", "נקטינן", "מת", "שטחנו", "אין", "לו", "רקב", "איבעיא", "להו", "טחנו", "וחזר", "והרקיב", "מהו", "מידי", "הוא", "טעמא", "אלא", "דאיכא", "בשר", "וגידים", "ועצמות", "והאיכא", "או", "דלמא", "כברייתו", "בעינן", "וליכא", "תיקו"]

def test (intactRequired decayed : Bool) := decayed && !intactRequired
def passage (p : Person) (later : Bool) : Option Bool :=
  if p = «abaye» && !later then some false else none
theorem limit : passage «abaye» false = some false ∧ passage «abaye» true = none ∧
    words.getLast? = some "תיקו" ∧ (words.drop 19).take 3 = ["בשר","וגידים","ועצמות"] := by decide
theorem separate (later : Bool) : test true later ≠ test false later ↔ later = true := by
  cases later <;> decide

end Talmud.LaterDecay
