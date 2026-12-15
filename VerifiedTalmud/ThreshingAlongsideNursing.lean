import VerifiedTalmud.Catalog
/-! 26a:16–18. Fix actual work while the animal is brought to nurse. The disputed purpose is threshing. Compare the proposed verse reading with the two outcomes. Leave the following resolution separate. -/
namespace Talmud.ThreshingAlongsideNursing
open Catalog

def paragraph16 : List String := ["ת\"ש", "הכניסה", "לרבקה", "ודשה", "כשירה", "בשביל", "שתינק", "ותדוש", "פסולה"]
def paragraph17 : List String := ["והא", "הכא", "דלא", "אפשר", "וקא", "מיכוין", "וקתני", "פסולה", "שאני", "התם", "דכתיב", "אשר", "לא", "עובד", "בה", "מכל", "מקום"]
def paragraph18 : List String := ["אי", "הכי", "אפילו", "רישא", "נמי"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev disqualifies (worked intended unrestricted : Bool) := worked && (intended || unrestricted)

theorem textualCase (i : Bool) :
    ((words.drop 1).take 8 = ["הכניסה", "לרבקה", "ודשה", "כשירה", "בשביל", "שתינק", "ותדוש", "פסולה"]) ∧
    (disqualifies true i false = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (w : Bool) :
    ((words.drop 20).take 6 = ["אשר", "לא", "עובד", "בה", "מכל", "מקום"] ∧
     (words.drop 26).take 5 = ["אי", "הכי", "אפילו", "רישא", "נמי"]) ∧
    (disqualifies w false true ≠ disqualifies w false false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ThreshingAlongsideNursing
