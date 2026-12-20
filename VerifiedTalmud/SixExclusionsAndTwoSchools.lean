import VerifiedTalmud.Catalog
import VerifiedTalmud.FifteenRelationshipsAcrossTwoPages
/-! 13a:15–16, 13a:17. Remove prefixed conjunctions. For the women here married to others, the co-wife impediment of the earlier fifteen does not arise. Test the actual descriptions across both lists. Use the two consequent rulings on the next side. For a co-wife in dispute, contrast marriage to the brother with ḥalitza, assuming no other obstacle. Each act reverses the schools’ results. -/
namespace Talmud.SixExclusionsAndTwoSchools
open Catalog

def paragraph15 : List String := ["מתני׳", "שש", "עריות", "חמורות", "מאלו", "מפני", "שנשואות", "לאחרים", "צרותיהן", "מותרו'"]
def paragraph16 : List String := ["אמו", "ואשת", "אביו", "ואחות", "אביו", "אחותו", "מאביו", "ואשת", "אחי", "אביו", "ואשת", "אחיו", "מאביו"]
def paragraph17 : List String := ["בית", "שמאי", "מתירין", "הצרות", "לאחים", "ובית", "הלל", "אוסרים"]
def context13bp1 : List String := ["חלצו", "ב\"ש", "פוסלין", "מן", "הכהונה", "ובית", "הלל", "מכשירין", "נתייבמו", "בית", "שמאי", "מכשירין", "ובית", "הלל", "פוסלין"]
def words : List String := paragraph15 ++ paragraph16 ++ paragraph17

def six := ["אמו","אשת אביו","אחות אביו","אחותו מאביו","אשת אחי אביו","אשת אחיו מאביו"]
def qualified (shammai married : Bool) := shammai == married

theorem otherHusbands :
    ((words.drop 1).take 4 = ["שש", "עריות", "חמורות", "מאלו"] ∧
     (words.drop 10).take 13 = ["אמו", "ואשת", "אביו", "ואחות", "אביו", "אחותו", "מאביו", "ואשת", "אחי", "אביו", "ואשת", "אחיו", "מאביו"]) ∧
    (six.Nodup ∧ six.length = 6 ∧ six.all (fun x => !FifteenRelationshipsAcrossTwoPages.relations.contains x) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem oppositeAssessments (m s : Bool) :
    ((context13bp1.drop 0).take 8 = ["חלצו", "ב\"ש", "פוסלין", "מן", "הכהונה", "ובית", "הלל", "מכשירין"] ∧
     (context13bp1.drop 8).take 7 = ["נתייבמו", "בית", "שמאי", "מכשירין", "ובית", "הלל", "פוסלין"] ∧
     (words.drop 23).take 8 = ["בית", "שמאי", "מתירין", "הצרות", "לאחים", "ובית", "הלל", "אוסרים"]) ∧
    (qualified true m ≠ qualified false m ∧ qualified s true ≠ qualified s false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.SixExclusionsAndTwoSchools
