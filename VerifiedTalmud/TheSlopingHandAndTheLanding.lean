import VerifiedTalmud.Catalog
/-! 78b:17–18. Rav Yehuda’s sloping hand cannot retain the document. Assume no other means of receipt. With no retention, the proposed four-cubit route depends on coming to rest there. The answer denies that premise. -/
namespace Talmud.TheSlopingHandAndTheLanding
open Catalog

def paragraph17 : List String := ["אמר", "רב", "יהודה", "היתה", "ידה", "עשויה", "כקטפרס", "וזרקו", "לה", "אף", "על", "פי", "שהגיע", "גט", "לידה", "אינה", "מגורשת"]
def paragraph18 : List String := ["אמאי", "הא", "כי", "נפיל", "בארבע", "אמות", "דידה", "קא", "נפיל", "בדלא", "נח"]

def words : List String := paragraph17 ++ paragraph18
abbrev received (touch holds restsNearby : Bool) := (touch && holds) || restsNearby

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 4 = ["היתה", "ידה", "עשויה", "כקטפרס"] ∧
     (words.drop 9).take 8 = ["אף", "על", "פי", "שהגיע", "גט", "לידה", "אינה", "מגורשת"]) ∧
    (received t false false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 21).take 7 = ["בארבע", "אמות", "דידה", "קא", "נפיל", "בדלא", "נח"]) ∧
    (received true false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheSlopingHandAndTheLanding
