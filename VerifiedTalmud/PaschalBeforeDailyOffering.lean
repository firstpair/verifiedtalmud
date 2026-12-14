import VerifiedTalmud.Catalog
/-! 91a:17–18. A true flag marks slaughter after midday. Let p be when the Paschal offering is slaughtered and t when the daily offering’s blood is sprinkled. Its blood is stirred until then and sprinkled at some later time s. -/
namespace Talmud.PaschalBeforeDailyOffering
open Catalog

def paragraph17 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרב", "אשי", "לרבינא", "שחטו", "קודם", "חצות", "פסול", "מפני", "שנאמר", "בו", "(שמות", "יב,", "ו)", "בין", "הערבים", "קודם", "לתמיד", "כשר", "ויהא", "ממרס", "בדמו", "עד", "שיזרוק", "הדם"]
def paragraph18 : List String := ["הכא", "במאי", "עסקינן", "כגון", "דקדים", "שחטיה", "לתמיד", "ברישא", "אמר", "ליה", "רב", "אחא", "סבא", "לרב", "אשי", "מתניתין", "נמי", "דיקא", "דקתני", "עד", "שיזרק", "הדם", "(תמיד)", "ולא", "קתני", "עד", "שישחוט", "ויזרק", "דם", "ש\"מ:"]

def words : List String := paragraph17 ++ paragraph18
abbrev valid (afterNoon : Bool) := afterNoon

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 42).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 8).take 4 = ["שחטו", "קודם", "חצות", "פסול"]) ∧
    (valid n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (p t s : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 48).take 3 = ["עד", "שיזרק", "הדם"]) ∧
    (p < t → t < s → p < s) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PaschalBeforeDailyOffering
