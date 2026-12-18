import VerifiedTalmud.Catalog
/-! 20a:16–17. The flag says whether she was widowed from marriage; either way she performs ḥalitza. The flags say whether a positive and a negative command forbid her. A bare negative would be overridden by the levirate. -/
namespace Talmud.WidowForTheHighPriest
open Catalog

def paragraph16 : List String := ["אלמנה", "לכהן", "גדול:", "קפסיק", "ותני", "לא", "שנא", "מן", "הנשואין", "ולא", "שנא", "מן", "האירוסין"]
def paragraph17 : List String := ["בשלמא", "מן", "הנשואין", "עשה", "ולא", "תעשה", "ואין", "עשה", "דוחה", "לא", "תעשה", "ועשה", "אלא", "מן", "האירוסין", "לא", "תעשה", "גרידא", "הוא", "יבא", "עשה", "וידחה", "לא", "תעשה"]

def words : List String := paragraph16 ++ paragraph17
abbrev halitza2368 (fromMarriage : Bool) : Bool := true
abbrev overridden2368 (positive negative : Bool) : Bool := negative && !positive

theorem textualCase  :
    ((words.drop 3).take 10 = ["קפסיק", "ותני", "לא", "שנא", "מן", "הנשואין", "ולא", "שנא", "מן", "האירוסין"]) ∧
    (halitza2368 true = true ∧ halitza2368 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 12 = ["אלא", "מן", "האירוסין", "לא", "תעשה", "גרידא", "הוא", "יבא", "עשה", "וידחה", "לא", "תעשה"]) ∧
    (overridden2368 false true = true ∧ overridden2368 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WidowForTheHighPriest
