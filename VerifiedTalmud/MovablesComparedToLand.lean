import VerifiedTalmud.Catalog
/-! 28b:8–9. The flags mark the view that compares movables to land and that the property is movable. Ḥizkiya bar Bilotu (no catalog entry) asks: let us compare movables to land. Same flags. This follows the view that does not compare them, so movables are not treated as land. -/
namespace Talmud.MovablesComparedToLand
open Catalog

def paragraph8 : List String := ["שמעה", "חזקיה", "בר", "בילוטו", "ואזל", "אמר", "קמיה", "דר'", "אבהו", "וליקיש", "מטלטלי", "לקרקעות"]
def paragraph9 : List String := ["לאו", "תנאי", "היא", "דאיכא", "דמקיש", "ואיכא", "דלא", "מקיש", "כמ\"ד", "לא", "מקשינן:"]

def words : List String := paragraph8 ++ paragraph9
abbrev compareMovables (hekeshView movable : Bool) : Bool := hekeshView || !movable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 8).take 1 = ["אבהו"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 9).take 3 = ["וליקיש", "מטלטלי", "לקרקעות"]) ∧
    (compareMovables true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 15).take 5 = ["דאיכא", "דמקיש", "ואיכא", "דלא", "מקיש"]) ∧
    (compareMovables false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MovablesComparedToLand
