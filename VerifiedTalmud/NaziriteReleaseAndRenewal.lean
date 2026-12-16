import VerifiedTalmud.Catalog
/-! 8b:14–15. Permission to drink ordinary wine does not meet the first tanna’s criterion concerning sacred food. Eliezer ben Ya’akov counts the release from restriction. Beginning a fresh term after impurity is different. The abbreviation alone does not resolve numbered namesakes. -/
namespace Talmud.NaziriteReleaseAndRenewal
open Catalog

def paragraph14 : List String := ["ונזיר", "מאי", "טעמא", "לא", "תני", "סוף", "סוף", "נזיר", "נמי", "כי", "מייתי", "קרבן", "לאישתרויי", "למישתי", "יין", "דחולין", "הוא"]
def paragraph15 : List String := ["ור\"א", "דקתני", "נזיר", "למישרי", "נפשיה", "ניתני", "נמי", "נזיר", "טמא", "כי", "קא", "מייתי", "קרבן", "למיחל", "עליה", "נזירות", "בטהרה", "הוא"]

def words : List String := paragraph14 ++ paragraph15
abbrev listed133 (ordinaryReleaseCounts restart : Bool) := ordinaryReleaseCounts && !restart

theorem textualCase  :
    ((words.drop 12).take 5 = ["לאישתרויי", "למישתי", "יין", "דחולין", "הוא"]) ∧
    (listed133 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 17).take 3 = ["ור\"א", "דקתני", "נזיר"] ∧
     (words.drop 30).take 5 = ["למיחל", "עליה", "נזירות", "בטהרה", "הוא"]) ∧
    (listed133 true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.NaziriteReleaseAndRenewal
