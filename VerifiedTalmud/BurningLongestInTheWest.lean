import VerifiedTalmud.Catalog
/-! 86b:9–10. Israel walked forty years in the wilderness by His light, so the lamp is not for light but testimony. The first flag is a need of light; the second that Israel was led by His light. The western lamp receives oil equal to the others yet the priest lit the others from it and finished with it. The first flag is equal oil; the second that it outlasts the others. -/
namespace Talmud.BurningLongestInTheWest
open Catalog

def paragraph9 : List String := ["ואם", "תאמר", "לאורה", "אני", "צריך", "והלא", "כל", "ארבעים", "שנה", "שהלכו", "ישראל", "במדבר", "לא", "הלכו", "אלא", "לאורו", "אלא", "עדות", "הוא", "לכל", "באי", "עולם", "שהשכינה", "שורה", "בישראל"]
def paragraph10 : List String := ["מאי", "עדותה", "אמר", "רבא", "זה", "נר", "מערבי", "שנותנין", "בה", "שמן", "כנגד", "חברותיה", "וממנה", "היה", "מדליק", "ובה", "היה", "מסיים:"]

def words : List String := paragraph9 ++ paragraph10
abbrev forLight (needsLight ledByHisLight : Bool) := needsLight && !ledByHisLight
abbrev testimony (equalOil outlasts : Bool) := equalOil && outlasts

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 27).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 11 = ["והלא", "כל", "ארבעים", "שנה", "שהלכו", "ישראל", "במדבר", "לא", "הלכו", "אלא", "לאורו"]) ∧
    (forLight n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 27).take 13 = ["אמר", "רבא", "זה", "נר", "מערבי", "שנותנין", "בה", "שמן", "כנגד", "חברותיה", "וממנה", "היה", "מדליק"]) ∧
    (testimony true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BurningLongestInTheWest
