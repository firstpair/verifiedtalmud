import VerifiedTalmud.Catalog
/-! 51a:5–6. Encode only the reported descriptions in the baraita. The later distinction about intoxication concerns the whole body. Compare only the three organs common to both reports under the proposed wine interpretation. This formalizes the objection. -/
namespace Talmud.TheTwoReportsOnTheMorningDrink
open Catalog

def paragraph5 : List String := ["תנו", "רבנן", "אספרגוס", "יפה", "ללב", "וטוב", "לעינים", "וכ\"ש", "לבני", "מעים", "והרגיל", "בו", "יפה", "לכל", "גופו", "והמשתכר", "הימנו", "קשה", "לכל", "גופו"]
def paragraph6 : List String := ["מדקתני", "יפה", "ללב", "מכלל", "דבחמרא", "עסקינן", "וקתני", "וכל", "שכן", "לבני", "מעים", "והתניא", "ללע\"ט", "יפה", "לרמ\"ת", "קשה"]

def words : List String := paragraph5 ++ paragraph6
inductive Part where | heart | eyes | intestines deriving DecidableEq
open Part
abbrev firstPositive (_p : Part) := true
abbrev secondPositive (p : Part) := decide (p ≠ intestines)

theorem textualCase  :
    ((words.drop 2).take 8 = ["אספרגוס", "יפה", "ללב", "וטוב", "לעינים", "וכ\"ש", "לבני", "מעים"]) ∧
    (firstPositive heart = firstPositive eyes ∧ firstPositive intestines = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Part) :
    ((words.drop 23).take 3 = ["מכלל", "דבחמרא", "עסקינן"] ∧
     (words.drop 31).take 5 = ["והתניא", "ללע\"ט", "יפה", "לרמ\"ת", "קשה"]) ∧
    (firstPositive p ≠ secondPositive p ↔ p = intestines) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheTwoReportsOnTheMorningDrink
