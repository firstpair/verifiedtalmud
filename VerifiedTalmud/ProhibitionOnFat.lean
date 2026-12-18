import VerifiedTalmud.Catalog
/-! 103a:16–17. The flag says whether the fat was permitted for other use. It was permitted in benefit. -/
namespace Talmud.ProhibitionOnFat
open Catalog

def paragraph16 : List String := ["מר", "סבר", "אתי", "חייל", "מידי", "דהוה", "אחלב", "דאמר", "מר", "התורה", "אמרה", "יבא", "איסור", "נבלה", "יחול", "על", "איסור", "חלב", "ויבא", "איסור", "טרפה", "יחול", "על", "איסור", "חלב"]
def paragraph17 : List String := ["ואידך", "אחלב", "הוא", "דחייב", "דהותר"]

def words : List String := paragraph16 ++ paragraph17
abbrev appliesOnFat2309 (wasPermitted : Bool) := wasPermitted

theorem textualCase  :
    ((words.drop 11).take 7 = ["יבא", "איסור", "נבלה", "יחול", "על", "איסור", "חלב"]) ∧
    (appliesOnFat2309 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 4 = ["אחלב", "הוא", "דחייב", "דהותר"]) ∧
    (appliesOnFat2309 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProhibitionOnFat
