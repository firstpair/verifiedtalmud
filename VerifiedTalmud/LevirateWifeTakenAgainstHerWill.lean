import VerifiedTalmud.Catalog
/-! 8b:14–15. First flag: an ordinary marriage; second: the levirate union was consummated. Once he has consummated, she is fully his wife: he divorces her with a bill of divorce and may take her back. First flag: he consummated the union; second: she consented. The union takes effect even against her will. Rabbi Yehuda HaNasi derives these rules from other words of the verse. -/
namespace Talmud.LevirateWifeTakenAgainstHerWill
open Catalog

def paragraph14 : List String := ["מיבעי", "להו", "לכדרבי", "יוסי", "בר", "חנינא", "דאמר", "רבי", "יוסי", "בר", "חנינא", "ולקחה", "מלמד", "שמגרשה", "בגט", "ומחזירה", "ויבמה", "על", "כרחה"]
def paragraph15 : List String := ["ורבי", "דרבי", "יוסי", "בר", "חנינא", "מלאשה", "נפקא", "על", "כרחה", "מיבמה", "יבא", "עליה", "נפקא"]

def words : List String := paragraph14 ++ paragraph15
abbrev needsGet (married consummated : Bool) : Bool := married || consummated
abbrev validLevirate (consummated willing : Bool) : Bool := consummated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 7).take 4 = ["רבי", "יוסי", "בר", "חנינא"]) else
  if p = «rabi» then decide ((words.drop 19).take 1 = ["ורבי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 12).take 4 = ["מלמד", "שמגרשה", "בגט", "ומחזירה"]) ∧
    (needsGet false true = true ∧ needsGet false false = false ∧ needsGet true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 16).take 3 = ["ויבמה", "על", "כרחה"]) ∧
    (validLevirate true w = true ∧ validLevirate false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.LevirateWifeTakenAgainstHerWill
