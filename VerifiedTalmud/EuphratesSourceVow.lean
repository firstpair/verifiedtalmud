import VerifiedTalmud.Catalog
/-! 55a:20–22. The first flag records that the water derives from the Euphrates, which the passage holds of all rivers. The second records the narrow wording that names only the Euphrates itself. Let r, t and p be the heights of an ordinary river, of the three rivers and of the Euphrates. -/
namespace Talmud.EuphratesSourceVow
open Catalog

def paragraph20 : List String := ["זכרותא", "דמיא", "פרת", "דאמר", "רב", "יהודה", "אמר", "רב", "הנודר", "ממימי", "פרת", "אסור", "בכל", "מימות", "שבעולם"]
def paragraph21 : List String := ["היכי", "דמי", "אילימא", "דאמר", "לא", "שתינא", "ממימי", "דפרת", "מי", "פרת", "הוא", "דלא", "שתינא", "הא", "מנהרא", "אחרינא", "שתינא"]
def paragraph22 : List String := ["אלא", "דאמר", "לא", "שתינא", "ממים", "דאתו", "מפרת", "דאמר", "רב", "יהודה", "אמר", "רב", "כל", "הנהרות", "למטה", "משלש", "נהרות", "וג'", "נהרות", "למטה", "מפרת", "והאיכא"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev barred (fromEuphrates plainWording : Bool) := fromEuphrates && !plainWording

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 3 = ["רב", "יהודה", "אמר"]) else
  if p = «rav» then decide ((words.drop 5).take 3 = ["יהודה", "אמר", "רב"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 7 = ["הנודר", "ממימי", "פרת", "אסור", "בכל", "מימות", "שבעולם"] ∧
     (words.drop 34).take 5 = ["לא", "שתינא", "ממים", "דאתו", "מפרת"]) ∧
    (barred true w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (r t p : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 44).take 5 = ["כל", "הנהרות", "למטה", "משלש", "נהרות"]) ∧
    (r < t → t < p → r < p) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EuphratesSourceVow
