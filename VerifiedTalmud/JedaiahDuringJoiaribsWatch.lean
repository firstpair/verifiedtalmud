import VerifiedTalmud.Catalog
/-! 110b:1–3. The flag says whether it was given in Jedaiah’s own watch. Given during Joiarib’s watch; it stands unresolved. -/
namespace Talmud.JedaiahDuringJoiaribsWatch
open Catalog

def paragraph1 : List String := ["למשמרת", "ידעיה", "מהו"]
def paragraph2 : List String := ["היכי", "דמי", "אילימא", "דיהביה", "לידעיה", "במשמרת", "ידעיה", "הא", "אית", "ביה"]
def paragraph3 : List String := ["לא", "צריכא", "דיהביה", "לידעיה", "במשמרתו", "דיהויריב", "מאי", "מי", "אמרינן", "כיון", "דלאו", "משמרתו", "הוא", "ולא", "כלום", "הוא", "או", "דלמא", "כיון", "דלא", "חזי", "ליה", "מעיקרא", "לידעיה", "קאי", "תיקו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev clear2614 (ownWatch : Bool) : Bool := ownWatch

theorem textualCase  :
    ((words.drop 0).take 3 = ["למשמרת", "ידעיה", "מהו"]) ∧
    (clear2614 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 6 = ["לא", "צריכא", "דיהביה", "לידעיה", "במשמרתו", "דיהויריב"]) ∧
    (clear2614 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JedaiahDuringJoiaribsWatch
