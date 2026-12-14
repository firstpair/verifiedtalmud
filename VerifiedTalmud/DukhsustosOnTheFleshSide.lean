import VerifiedTalmud.Catalog
/-! 32b:1–2. The first flag marks dukhsustos, the second writing on the flesh side; together they disqualify the phylacteries. The first flag marks a change of side, the second the lenient view in the baraita; the first opinion declares it unfit, and only the lenient Tanna allows it. The lenient Tanna’s name is bracketed and given in two versions, so nobody is named. -/
namespace Talmud.DukhsustosOnTheFleshSide
open Catalog

def paragraph1 : List String := ["דכתבינהו", "אדוכסוסטוס", "במקום", "בשר"]
def paragraph2 : List String := ["ואיבעית", "אימא", "שינה", "בזה", "ובזה", "תנאי", "היא", "דתניא", "שינה", "בזה", "ובזה", "פסול", "ר'", "[אחא", "מכשיר", "משום", "רבי]", "אחאי", "ברבי", "חנינא", "ואמרי", "לה", "משמיה", "דרבי", "עקיבא", "ברבי", "חנינא"]

def words : List String := paragraph1 ++ paragraph2
abbrev tefillinFit (onDukhsustos fleshSide : Bool) := !(onDukhsustos && fleshSide)
abbrev fitAfterChange (changed lenient : Bool) := !changed || lenient

theorem textualCase (f : Bool) :
    ((words.drop 0).take 4 = ["דכתבינהו", "אדוכסוסטוס", "במקום", "בשר"]) ∧
    (tefillinFit true f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (l : Bool) :
    ((words.drop 12).take 4 = ["שינה", "בזה", "ובזה", "פסול"]) ∧
    (fitAfterChange true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.DukhsustosOnTheFleshSide
