import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 13a:2–3. The first flag selects Rabbi Yehuda HaNasi’s view rather than Rabbi Yosei son of Rabbi Yehuda’s; the second marks stalks brought in to make dough. Stalks brought in for dough become untithed produce on the Festival itself when the owner decides to husk them. -/
namespace Talmud.StalksBroughtForHuskingOnTheFestival
open Catalog

def paragraph2 : List String := ["למוללן", "במלילות", "רבי", "מחייב", "ור'", "יוסי", "ברבי", "יהודה", "פוטר"]
def paragraph3 : List String := ["ולרבי", "יוסי", "ברבי", "יהודה", "נמי", "משכחת", "לה", "כגון", "שהכניס", "שבלין", "לעשות", "מהן", "עיסה", "ונמלך", "עליהן", "למוללן", "ביום", "טוב", "דטבלא", "ביומיה"]

def words : List String := paragraph2 ++ paragraph3
abbrev mustTithe (rabbiView broughtForDough husksOnFestival : Bool) : Bool := if broughtForDough then husksOnFestival else rabbiView

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 1 = ["רבי"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 5).take 1 = ["יוסי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((paragraph2.drop 5).take 3 = ["יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (participant «rabbi-yehudah-b-ilai» = true) ∧
    ((inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 0).take 9 = ["למוללן", "במלילות", "רבי", "מחייב", "ור'", "יוסי", "ברבי", "יהודה", "פוטר"]) ∧
    (mustTithe r false false = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h : Bool) :
    (participant «rabbi-yehudah-b-ilai» = true) ∧
    ((inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 22).take 5 = ["ונמלך", "עליהן", "למוללן", "ביום", "טוב"]) ∧
    (mustTithe false true h = true ↔ h = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.StalksBroughtForHuskingOnTheFestival
