import VerifiedTalmud.Catalog
/-! 141a:1–2. It has saliva. Not careful. -/
namespace Talmud.DonkeyAndCowMouths
open Catalog

def paragraph1 : List String := ["דאית", "לה", "רירי"]
def paragraph2 : List String := ["והא", "דקתני", "נוטלין", "מלפני", "בהמה", "שפיה", "רע", "בחמור", "דלא", "דייק", "ואכיל", "ונותנין", "לפני", "בהמה", "שפיה", "יפה", "בפרה", "דדייקא", "ואכלה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev careful3775 (cow : Bool) : Bool := cow

theorem textualCase  :
    ((words.drop 0).take 3 = ["דאית", "לה", "רירי"]) ∧
    (careful3775 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 4 = ["בחמור", "דלא", "דייק", "ואכיל"]) ∧
    (careful3775 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DonkeyAndCowMouths
