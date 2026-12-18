import VerifiedTalmud.Catalog
/-! 66b:1–2. The flags say whether the owner despairs and the thief wants it. Despair and wish. -/
namespace Talmud.DespairAndWishToAcquire
open Catalog

def paragraph1 : List String := ["אומר", "לו", "הרי", "שלך", "לפניך", "והאי", "כיון", "דמטא", "עידן", "איסורא", "ודאי", "מייאש", "ואי", "ס\"ד", "יאוש", "קנה", "אמאי", "אומר", "לו", "הרי", "שלך", "לפניך", "דמי", "מעליא", "בעי", "שלומי", "ליה"]
def paragraph2 : List String := ["א\"ל", "כי", "קאמינא", "אנא", "זה", "מתייאש", "וזה", "רוצה", "לקנות", "האי", "זה", "מתייאש", "וזה", "אינו", "רוצה", "לקנות"]

def words : List String := paragraph1 ++ paragraph2
abbrev acquires3238 (despair wants : Bool) : Bool := despair && wants

theorem textualCase  :
    ((words.drop 0).take 5 = ["אומר", "לו", "הרי", "שלך", "לפניך"]) ∧
    (acquires3238 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 5 = ["זה", "מתייאש", "וזה", "רוצה", "לקנות"]) ∧
    (acquires3238 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DespairAndWishToAcquire
