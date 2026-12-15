import VerifiedTalmud.Catalog
/-! 32b:26. Treat the Gemara’s a fortiori ordering for reaching the shofar as an implication between restrictions. The stronger restriction alone is compatible with permitting the lesser under this one-way inference. -/
namespace Talmud.ListingTheLessObviousRestrictionFirst
open Catalog

def words : List String := ["לא", "עולין", "באילן", "ולא", "רוכבין", "על", "גבי", "בהמה", "כו':", "השתא", "דרבנן", "אמרת", "לא", "דאורייתא", "מיבעיא", "זו", "ואין", "צריך", "לומר", "זו", "קתני:"]

abbrev implied (rabbinicBlocked : Bool) (torahBlocked : Bool) := rabbinicBlocked → torahBlocked

theorem textualCase (t : Bool) :
    ((words.drop 0).take 8 = ["לא", "עולין", "באילן", "ולא", "רוכבין", "על", "גבי", "בהמה"] ∧
     (words.drop 9).take 6 = ["השתא", "דרבנן", "אמרת", "לא", "דאורייתא", "מיבעיא"]) ∧
    (implied true t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    ((words.drop 15).take 6 = ["זו", "ואין", "צריך", "לומר", "זו", "קתני:"]) ∧
    (implied false true ∧ ¬ implied true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ListingTheLessObviousRestrictionFirst
