import VerifiedTalmud.Catalog
/-! 127b:4–5. Does not heal. Until it falls. -/
namespace Talmud.UntilItFalls
open Catalog

def paragraph4 : List String := ["היכי", "דמי", "אי", "דמעלין", "ארוכה", "אפילו", "טומאת", "אוכלין", "נמי", "לא", "ליטמו", "ואי", "דאין", "מעלין", "ארוכה", "טומאת", "נבלה", "נמי", "ליטמו"]
def paragraph5 : List String := ["לעולם", "דאין", "מעלין", "ארוכה", "ושאני", "טומאת", "נבלה", "דרחמנא", "אמר", "(ויקרא", "יא,", "לז)", "כי", "יפול", "עד", "שיפול"]

def words : List String := paragraph4 ++ paragraph5
abbrev carcass4768 : Bool := false

theorem textualCase  :
    ((words.drop 19).take 4 = ["לעולם", "דאין", "מעלין", "ארוכה"]) ∧
    (carcass4768 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 4 = ["כי", "יפול", "עד", "שיפול"]) ∧
    (carcass4768 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntilItFalls
