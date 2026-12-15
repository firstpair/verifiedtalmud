import VerifiedTalmud.Catalog
/-! 11b:17–18. Each option concerns a single woman acting for the household. Both readings allow either woman to perform halitza and exclude levirate marriage for the returning wife. Only the second reading allows the co-wife to enter levirate marriage. The existence of this alternative prevents the proposed proof from deciding the question. -/
namespace Talmud.AlternativeRepairsToTheCoWifeClause
open Catalog

def paragraph17 : List String := ["ת\"ש", "המחזיר", "גרושתו", "משנשאת", "היא", "וצרתה", "חולצת", "היא", "וצרתה", "ס\"ד", "[אלא]", "אימא", "או", "היא", "או", "צרתה"]
def paragraph18 : List String := ["ולאו", "תרוצי", "קמתרצת", "לה", "תריץ", "הכי", "היא", "חולצת", "צרתה", "או", "חולצת", "או", "מתייבמת"]

def words : List String := paragraph17 ++ paragraph18
abbrev available67 (second coWife marriage : Bool) := !marriage || (second && coWife)

theorem textualCase (r c : Bool) :
    ((words.drop 11).take 5 = ["אימא", "או", "היא", "או", "צרתה"] ∧
     (words.drop 22).take 7 = ["היא", "חולצת", "צרתה", "או", "חולצת", "או", "מתייבמת"]) ∧
    (available67 r c false = true ∧ available67 r false true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

theorem consequence (c m : Bool) :
    ((words.drop 20).take 9 = ["תריץ", "הכי", "היא", "חולצת", "צרתה", "או", "חולצת", "או", "מתייבמת"]) ∧
    ((available67 false c m ≠ available67 true c m) ↔ c = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

end Talmud.AlternativeRepairsToTheCoWifeClause
