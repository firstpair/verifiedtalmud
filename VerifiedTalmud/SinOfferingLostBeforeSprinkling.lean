import VerifiedTalmud.Catalog
/-! 22b:8–10. The first flag selects Rabbi Yehuda HaNasi’s view, for whom a sin offering lost when its replacement was designated is left to die; the second says blood already in the cup counts as sprinkled. If blood in the cup counts as sprinkled, the found animal is left to die; if not, it is still as though it was lost at the designation, and it grazes. The dilemma is not resolved here. -/
namespace Talmud.SinOfferingLostBeforeSprinkling
open Catalog

def paragraph8 : List String := ["בעי", "רב", "פפא", "אבודה", "בכוס", "מהו", "אליבא", "דמאן", "אילימא", "אליבא", "דרבי", "האמר", "אבודה", "בשעת", "הפרשה", "מתה"]
def paragraph9 : List String := ["אלא", "כי", "קמיבעיא", "ליה", "אליבא", "דרבנן", "מי", "אמרינן", "כי", "אמרי", "רבנן", "בשעת", "הפרשה", "רועה", "קודם", "שיקבל", "דמה", "בכוס", "אבל", "הכא", "סבירא", "להו", "כל", "העומד", "ליזרק", "כזרוק", "דמי"]
def paragraph10 : List String := ["או", "דלמא", "כמה", "דלא", "אזדריק", "דם", "כי", "אבדה", "בשעת", "הפרשה", "דמיא", "ורעיא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev leftToDie (rabbiRule bloodCountsAsSprinkled : Bool) : Bool := rabbiRule || bloodCountsAsSprinkled

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 4 = ["בעי", "רב", "פפא", "אבודה"]) else
  if p = «rabi» then decide ((words.drop 10).take 2 = ["דרבי", "האמר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 9).take 7 = ["אליבא", "דרבי", "האמר", "אבודה", "בשעת", "הפרשה", "מתה"]) ∧
    (leftToDie true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 38).take 5 = ["כל", "העומד", "ליזרק", "כזרוק", "דמי"] ∧
     (words.drop 45).take 4 = ["כמה", "דלא", "אזדריק", "דם"]) ∧
    (leftToDie false true = true ∧ leftToDie false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinOfferingLostBeforeSprinkling
