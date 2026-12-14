import VerifiedTalmud.Catalog
/-! 31a:15–16. The flags say the lulav needs a binding and the binding is of another kind. Only its own kind is valid; Rava adds that palm fiber and the root of the palm count as its kind. Because Rabbi Yehuda holds the lulav needs a binding, a binding of another kind would make five species instead of four. -/
namespace Talmud.BindingTheLulavWithItsOwnKind
open Catalog

def paragraph15 : List String := ["ולא", "בעי", "הדר", "והתנן", "אין", "אוגדין", "את", "הלולב", "אלא", "במינו", "דברי", "רבי", "יהודה", "מאי", "טעמא", "לאו", "משום", "דבעי", "הדר"]
def paragraph16 : List String := ["לא", "דהא", "אמר", "רבא", "אפילו", "בסיב", "ואפילו", "בעיקרא", "דדיקלא", "[ואלא]", "מאי", "טעמא", "דרבי", "יהודה", "התם", "דקא", "סבר", "לולב", "צריך", "אגד", "ואי", "מייתי", "מינא", "אחרינא", "הוה", "להו", "חמשה", "מינין"]

def words : List String := paragraph15 ++ paragraph16
abbrev bindingValid (needsBinding otherKind : Bool) : Bool := !(needsBinding && otherKind)
abbrev speciesCount (otherKind : Bool) : Nat := if otherKind then 5 else 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 4 = ["דברי", "רבי", "יהודה", "מאי"]) else
  if p = «rava» then decide ((words.drop 21).take 3 = ["אמר", "רבא", "אפילו"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 6 = ["אין", "אוגדין", "את", "הלולב", "אלא", "במינו"]) ∧
    (bindingValid true true = false ∧ bindingValid true false = true ∧ bindingValid false k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 8 = ["ואי", "מייתי", "מינא", "אחרינא", "הוה", "להו", "חמשה", "מינין"]) ∧
    (speciesCount true = 5 ∧ speciesCount false = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BindingTheLulavWithItsOwnKind
