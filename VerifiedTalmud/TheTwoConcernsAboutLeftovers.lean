import VerifiedTalmud.Catalog
/-! 21a:12–14. Fix the contrast drawn in the first proposed inference. Remains indicates uneaten leaven. Track the separate possibility of overlooking visible leftovers in the domesticated case. -/
namespace Talmud.TheTwoConcernsAboutLeftovers
open Catalog

def paragraph12 : List String := ["למה", "לי", "למיתנא", "בהמה", "למה", "לי", "למיתנא", "חיה", "צריכא", "דאי", "תנא", "בהמה", "דאי", "משיירא", "חזי", "לה", "אבל", "חיה", "דאי", "משיירא", "קמצנעא", "לה", "אימא", "לא"]
def paragraph13 : List String := ["ואי", "תנא", "חיה", "משום", "דאי", "משיירא", "מיהת", "מצנעא", "אבל", "בהמה", "זימנין", "דמשיירא", "ולא", "מסיק", "אדעתיה", "וקאי", "עליה", "בבל", "יראה", "ובבל", "ימצא", "אימא", "לא", "צריכא"]
def paragraph14 : List String := ["עופות", "ל\"ל", "איידי", "דתנא", "בהמה", "וחיה", "תנא", "נמי", "עופות:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev hidden (wild remains : Bool) := wild && remains
abbrev overlooked (wild remains notices : Bool) := !wild && remains && !notices

theorem textualCase (r : Bool) :
    ((words.drop 11).take 5 = ["בהמה", "דאי", "משיירא", "חזי", "לה"] ∧
     (words.drop 17).take 5 = ["חיה", "דאי", "משיירא", "קמצנעא", "לה"]) ∧
    (hidden true r ≠ hidden false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (w r n : Bool) :
    ((words.drop 32).take 7 = ["אבל", "בהמה", "זימנין", "דמשיירא", "ולא", "מסיק", "אדעתיה"] ∧
     (words.drop 45).take 3 = ["אימא", "לא", "צריכא"]) ∧
    (overlooked w r n = true ↔ w = false ∧ r = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> cases n <;> decide

end Talmud.TheTwoConcernsAboutLeftovers
