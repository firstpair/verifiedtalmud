import VerifiedTalmud.Catalog
/-! 54b:4–6. Partition only the listed domesticated animals according to the cattle and flock distinction. A term needed to exclude other species is still doing work even if separation can be derived independently. -/
namespace Talmud.CattleFlocksAndTheNeedToSpecifyGrain
open Catalog

def paragraph4 : List String := ["וכי", "תימא", "אי", "כתיב", "כל", "מעשר", "בהמה", "הוי", "אמינא", "אפילו", "חיה", "תחת", "תחת", "מקדשים", "גמר"]
def paragraph5 : List String := ["ואתי", "בק\"ו", "מחדש", "וישן", "בקר", "וצאן", "למה", "לי", "בקר", "וצאן", "הוא", "דאין", "מתעשרין", "מזה", "על", "זה", "אבל", "כבשים", "ועזים", "מתעשרין"]
def paragraph6 : List String := ["אבל", "הכא", "מי", "סגיא", "דלא", "כתיב", "דגן", "למעוטי", "שאר", "מינין"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
inductive Herd55 where | cattle | sheep | goat deriving DecidableEq
open Herd55
abbrev pooled55 (a b : Herd55) := (a = cattle ↔ b = cattle)
abbrev spare55 (neededForExclusion independentRule : Bool) := !neededForExclusion && independentRule

theorem textualCase (x : Herd55) :
    ((words.drop 23).take 12 = ["בקר", "וצאן", "הוא", "דאין", "מתעשרין", "מזה", "על", "זה", "אבל", "כבשים", "ועזים", "מתעשרין"]) ∧
    (pooled55 sheep x ↔ x = sheep ∨ x = goat) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (i : Bool) :
    ((words.drop 37).take 8 = ["מי", "סגיא", "דלא", "כתיב", "דגן", "למעוטי", "שאר", "מינין"]) ∧
    (spare55 true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.CattleFlocksAndTheNeedToSpecifyGrain
