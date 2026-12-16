import VerifiedTalmud.Catalog
/-! 49a:9–10. The proposed inference relies on both clauses concerning monetary improvement. A shift to family status removes that premise. The alternative reading describes a hairdresser. The prospective bride’s stated worry about gossip supplies a counterexample to assuming help is always welcome. -/
namespace Talmud.TheProposedAdvantageOfAHouseholdMember
open Catalog

def paragraph9 : List String := ["הכי", "השתא", "התם", "אידי", "ואידי", "דשבח", "ממון", "פליג", "ברישא", "והוא", "הדין", "בסיפא", "הכא", "דשבח", "יוחסים", "הוא", "אם", "איתא", "דפליג", "נתני"]
def paragraph10 : List String := ["איבעית", "אימא", "הכא", "נמי", "שבח", "יוחסים", "מי", "סברת", "מאי", "מגודלת", "גדולה", "ממש", "מאי", "מגודלת", "גדלת", "דאמרה", "היא", "לא", "ניחא", "לי", "דשקלה", "מילי", "מינאי", "ואזלא", "נדיא", "קמי", "שיבבותיי"]

def words : List String := paragraph9 ++ paragraph10
abbrev infer352 (sameKind earlierDispute : Bool) := sameKind && earlierDispute
abbrev welcome352 (help privacyCost : Bool) := help && !privacyCost

theorem textualCase (s : Bool) :
    ((words.drop 2).take 10 = ["התם", "אידי", "ואידי", "דשבח", "ממון", "פליג", "ברישא", "והוא", "הדין", "בסיפא"] ∧
     (words.drop 12).take 4 = ["הכא", "דשבח", "יוחסים", "הוא"]) ∧
    (infer352 s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 32).take 3 = ["מאי", "מגודלת", "גדלת"] ∧
     (words.drop 37).take 10 = ["לא", "ניחא", "לי", "דשקלה", "מילי", "מינאי", "ואזלא", "נדיא", "קמי", "שיבבותיי"]) ∧
    (welcome352 true false = true ∧ welcome352 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheProposedAdvantageOfAHouseholdMember
