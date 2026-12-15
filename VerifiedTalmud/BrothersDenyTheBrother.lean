import VerifiedTalmud.Catalog
/-! 135a:7–8. The flags mark that the other brothers agree and that one brother testified. Without the others’ agreement he takes only from the testifier’s share. The flags mark that the brothers denied the kinship and that they claim his estate. One who denied kinship has no claim; that is the difficulty. -/
namespace Talmud.BrothersDenyTheBrother
open Catalog

def paragraph7 : List String := ["זה", "אחי", "אינו", "נאמן:", "ואידך", "מאי", "קאמרי", "אי", "קאמרי", "אחונא", "הוא", "אמאי", "יטול", "עמו", "בחלקו", "ותו", "לא", "אלא", "דקא", "אמרי", "לאו", "אחינו", "הוא"]
def paragraph8 : List String := ["אימא", "סיפא", "נפלו", "לו", "נכסים", "ממקום", "אחר", "יירשו", "אחיו", "עמו", "הא", "אמרי", "ליה", "לאו", "אחונא", "הוא"]

def words : List String := paragraph7 ++ paragraph8
abbrev sharesFromAll (othersAgree testifier : Bool) : Bool := othersAgree && testifier
abbrev entitled (deniedKinship claims : Bool) : Bool := !deniedKinship && claims

theorem textualCase (t : Bool) :
    ((words.drop 12).take 3 = ["יטול", "עמו", "בחלקו"]) ∧
    (sharesFromAll false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (c : Bool) :
    ((words.drop 30).take 3 = ["יירשו", "אחיו", "עמו"]) ∧
    (entitled true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BrothersDenyTheBrother
