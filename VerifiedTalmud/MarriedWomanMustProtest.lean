import VerifiedTalmud.Catalog
/-! 50b:4–5. The flags record that the holder is an outsider and that the field belongs to a married woman. The flags record that the protest is against the husband and that he dug pits, ditches and caves in her field. -/
namespace Talmud.MarriedWomanMustProtest
open Catalog

def paragraph4 : List String := ["ולא", "לאיש", "חזקה", "בנכסי", "אשתו:", "והאמר", "רב", "אשת", "איש", "צריכה", "למחות", "במאן", "אילימא", "באחר", "והאמר", "רב", "אין", "מחזיקין", "בנכסי", "אשת", "איש", "אלא", "לאו", "בבעל"]
def paragraph5 : List String := ["אמר", "רבא", "לעולם", "בבעל", "וכגון", "שחפר", "בה", "בורות", "שיחין", "ומערות"]

def words : List String := paragraph4 ++ paragraph5
abbrev presumption (outsider marriedWomansField : Bool) := outsider && !marriedWomansField
abbrev mustProtest (againstHusband dugPits : Bool) := againstHusband && dugPits

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 3 = ["והאמר", "רב", "אשת"]) else
  if p = «rava» then decide ((words.drop 24).take 3 = ["אמר", "רבא", "לעולם"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 5 = ["אין", "מחזיקין", "בנכסי", "אשת", "איש"]) ∧
    (presumption true m = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 28).take 6 = ["וכגון", "שחפר", "בה", "בורות", "שיחין", "ומערות"]) ∧
    (mustProtest true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MarriedWomanMustProtest
