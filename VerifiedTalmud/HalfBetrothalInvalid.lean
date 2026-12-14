import VerifiedTalmud.Catalog
/-! 43a:12–13. One from the wording “his heirs”, and one from Reish Lakish’s rule that ransom is paid only after death. The first flag records that the whole woman was betrothed, the second that she is fully free. Half a woman, or a woman half slave, is not betrothed. -/
namespace Talmud.HalfBetrothalInvalid
open Catalog

def paragraph12 : List String := ["אמר", "רבא", "שתי", "תשובות", "בדבר", "חדא", "דיורשיו", "קתני", "ועוד", "כופר", "הוא", "ואמר", "ריש", "לקיש", "כופר", "אין", "משתלם", "אלא", "לאחר", "מיתה", "אלא", "אמר", "רבא", "ראוי", "ליטול", "ואין", "לו"]
def paragraph13 : List String := ["אמר", "רבא", "כשם", "שהמקדש", "חצי", "אשה", "אינה", "מקודשת", "כך", "חציה", "שפחה", "וחציה", "בת", "חורין", "שנתקדשה", "אין", "קדושיה", "קדושין"]

def words : List String := paragraph12 ++ paragraph13
abbrev betrothalValid (wholeWoman fullyFree : Bool) := wholeWoman && fullyFree

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "שתי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 3 = ["ריש", "לקיש", "כופר"]) else
  false

theorem textualCase (h r : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 3 = ["שתי", "תשובות", "בדבר"]) ∧
    (h = 1 → r = 1 → h + r = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 41).take 4 = ["שנתקדשה", "אין", "קדושיה", "קדושין"]) ∧
    (betrothalValid false f = false ∧ betrothalValid w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases f <;> decide

end Talmud.HalfBetrothalInvalid
