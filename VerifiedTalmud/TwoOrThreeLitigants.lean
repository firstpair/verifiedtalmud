import VerifiedTalmud.Catalog
/-! 30a:7–8. The verse names two, while three parties may also come to court; so a count of two that excludes three points to witnesses. The first flag marks the same word “two” in both verses, the second that the other verse speaks of witnesses; the analogy holds even if the verse might mean plaintiff and defendant. -/
namespace Talmud.TwoOrThreeLitigants
open Catalog

def paragraph7 : List String := ["תניא", "אידך", "ועמדו", "שני", "האנשים", "בעדים", "הכתוב", "מדבר", "אתה", "אומר", "בעדים", "או", "אינו", "אלא", "בבעלי", "דינין", "אמרת", "וכי", "שנים", "באים", "לדין", "שלשה", "אין", "באין", "לדין", "ואם", "נפשך", "לומר", "נאמר", "כאן", "שני", "ונאמר", "להלן", "שני", "מה", "להלן", "בעדים", "אף", "כאן", "בעדים"]
def paragraph8 : List String := ["מאי", "אם", "נפשך", "לומר", "וכי", "תימא", "בתובע", "ונתבע", "קא", "משתעי", "קרא", "נאמר", "כאן", "שני", "ונאמר", "להלן", "שני", "מה", "להלן", "בעדים", "אף", "כאן", "בעדים"]

def words : List String := paragraph7 ++ paragraph8
abbrev versePointsToWitnesses (partiesNamed : Nat) (litigantsCanBeMore : Bool) : Bool := partiesNamed == 2 && litigantsCanBeMore
abbrev analogyHolds (sameWord thereWitnesses : Bool) := sameWord && thereWitnesses

theorem textualCase  :
    ((words.drop 17).take 8 = ["וכי", "שנים", "באים", "לדין", "שלשה", "אין", "באין", "לדין"]) ∧
    (versePointsToWitnesses 2 true = true ∧ versePointsToWitnesses 3 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    ((words.drop 44).take 7 = ["וכי", "תימא", "בתובע", "ונתבע", "קא", "משתעי", "קרא"]) ∧
    (analogyHolds true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TwoOrThreeLitigants
