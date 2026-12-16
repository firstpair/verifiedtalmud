import VerifiedTalmud.Catalog
/-! 9b:23–24. Both transgressions carry karet, but only the forbidden fat case has a fixed offering. The first test disqualifies and the second does not. The Gemara leaves the criterion unresolved. The proof shows dependence on that choice without selecting it. -/
namespace Talmud.RavasUnresolvedComparisonOfSinOfferings
open Catalog

def paragraph23 : List String := ["ובעיין", "לה", "הכי", "בעי", "רבא", "חטאת", "חלב", "ששחטה", "על", "מי", "שמחוייב", "חטאת", "דטומאת", "מקדש", "וקדשיו", "מהו", "מי", "אמרי'", "כרת", "כמותה", "או", "דילמא", "אין", "קבוע", "כמותה"]
def paragraph24 : List String := ["תיקו:"]

def words : List String := paragraph23 ++ paragraph24
abbrev unfit218 (byPenalty samePenalty sameFixed : Bool) := if byPenalty then samePenalty else sameFixed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 3).take 12 = ["בעי", "רבא", "חטאת", "חלב", "ששחטה", "על", "מי", "שמחוייב", "חטאת", "דטומאת", "מקדש", "וקדשיו"] ∧
     (words.drop 16).take 9 = ["מי", "אמרי'", "כרת", "כמותה", "או", "דילמא", "אין", "קבוע", "כמותה"]) ∧
    (unfit218 true true false = true ∧ unfit218 false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 25).take 1 = ["תיקו:"]) ∧
    (unfit218 p true false ≠ unfit218 (!p) true false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RavasUnresolvedComparisonOfSinOfferings
