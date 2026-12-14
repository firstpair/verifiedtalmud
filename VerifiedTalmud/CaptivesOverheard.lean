import VerifiedTalmud.Catalog
/-! 45a:21–22. The flag records that they preferred to be taken farther away so as not to be redeemed. Two fled, the sage and the man with him, and one was caught and killed. -/
namespace Talmud.CaptivesOverheard
open Catalog

def paragraph21 : List String := ["אמר", "נשי", "כל", "מילי", "דאית", "להו", "סדרן", "להדדי", "בבית", "הכסא", "שמעינהו", "דקאמרן", "עדי", "גוברין", "ונהרדעי", "גוברין", "לימא", "להו", "לשבוייהו", "דלירחקינהו", "מהכא", "דלא", "ליתו", "אינשין", "ולישמעי", "וליפרקינן"]
def paragraph22 : List String := ["קם", "ערק", "אתא", "איהו", "וההוא", "גברא", "לדידיה", "איתרחיש", "ליה", "ניסא", "עבר", "במברא", "וההוא", "גברא", "אשכחוה", "וקטלוה", "כי", "הדרן", "ואתן", "אמר", "הוו", "קא", "בחשן", "קידרא", "בכשפים:"]

def words : List String := paragraph21 ++ paragraph22
abbrev wantRedeemed (preferCaptors : Bool) := !preferCaptors

theorem textualCase (p : Bool) :
    ((words.drop 12).take 4 = ["עדי", "גוברין", "ונהרדעי", "גוברין"] ∧
     (words.drop 19).take 7 = ["דלירחקינהו", "מהכא", "דלא", "ליתו", "אינשין", "ולישמעי", "וליפרקינן"]) ∧
    (wantRedeemed p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (f k : Nat) :
    ((words.drop 26).take 6 = ["קם", "ערק", "אתא", "איהו", "וההוא", "גברא"] ∧
     (words.drop 38).take 4 = ["וההוא", "גברא", "אשכחוה", "וקטלוה"]) ∧
    (f = 2 → k = 1 → f - k = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CaptivesOverheard
