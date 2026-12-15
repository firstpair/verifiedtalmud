import VerifiedTalmud.Catalog
/-! 52b:5–6. Fix management of the household and an inheritance claim. The predicate records when this particular evidence requirement is triggered. The proposed exception relies on trust arising from the honor of serving the orphans. The teaching retains the burden in the stated case. -/
namespace Talmud.TheWidowsDocumentsAndTheBurdenOfProof
open Catalog

def paragraph5 : List String := ["וכן", "האשה", "שהיא", "נושאת", "ונותנת", "בתוך", "הבית", "והיו", "אונות", "ושטרות", "יוצאין", "על", "שמה", "ואמרה", "שלי", "הן", "שנפלו", "לי", "מבית", "אבי", "אבא", "או", "מבית", "אבי", "אמא", "עליה", "להביא", "ראיה"]
def paragraph6 : List String := ["מאי", "וכן", "מהו", "דתימא", "אשה", "כיון", "דשביחא", "לה", "מילתא", "דאמרי", "קא", "טרחא", "קמי", "יתמי", "לא", "גזלה", "מיתמי", "קא", "משמע", "לן:"]

def words : List String := paragraph5 ++ paragraph6
abbrev proofNeeded (manages named inheritedClaim : Bool) := manages && named && inheritedClaim
abbrev suggested (trusted : Bool) (required : Bool) := required && !trusted

theorem textualCase (n : Bool) :
    ((words.drop 1).take 6 = ["האשה", "שהיא", "נושאת", "ונותנת", "בתוך", "הבית"] ∧
     (words.drop 11).take 2 = ["על", "שמה"] ∧
     (words.drop 18).take 10 = ["מבית", "אבי", "אבא", "או", "מבית", "אבי", "אמא", "עליה", "להביא", "ראיה"]) ∧
    (proofNeeded true n true = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (t : Bool) :
    ((words.drop 30).take 7 = ["מהו", "דתימא", "אשה", "כיון", "דשביחא", "לה", "מילתא"] ∧
     (words.drop 42).take 6 = ["לא", "גזלה", "מיתמי", "קא", "משמע", "לן:"]) ∧
    (suggested t (proofNeeded true true true) ≠ proofNeeded true true true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheWidowsDocumentsAndTheBurdenOfProof
