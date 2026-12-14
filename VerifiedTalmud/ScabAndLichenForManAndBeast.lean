import VerifiedTalmud.Catalog
/-! 43a:7–8. The first flag says the words “scab” and “lichen” appear for both, the second that they are free for exposition. The verbal analogy transfers the blemishes. Without being free the analogy could be refuted, since an animal is offered on the altar and a priest has more commandments. Both conditions are needed. -/
namespace Talmud.ScabAndLichenForManAndBeast
open Catalog

def paragraph7 : List String := ["מילף", "ילפי", "מהדדי", "דתניא", "באדם", "לא", "נאמר", "בו", "יבלת", "בבהמה", "לא", "נאמר", "דק", "תבלול", "מנין", "ליתן", "את", "האמור", "של", "זה", "בזה", "ואת", "האמור", "של", "זה", "בזה", "ת\"ל", "גרב", "גרב", "ילפת", "ילפת", "לגזירה", "שוה"]
def paragraph8 : List String := ["מפני", "דאי", "לא", "מפני", "איכא", "למיפרך", "אדם", "מבהמה", "לא", "יליף", "שכן", "היא", "עצמה", "קריבה", "לגבי", "מזבח", "בהמה", "מאדם", "לא", "ילפא", "שכן", "נתרבה", "במצות"]

def words : List String := paragraph7 ++ paragraph8
abbrev blemishTransfers (wordsInBoth freed : Bool) : Bool := wordsInBoth && freed

theorem textualCase  :
    ((words.drop 14).take 7 = ["מנין", "ליתן", "את", "האמור", "של", "זה", "בזה"]) ∧
    (blemishTransfers true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 33).take 6 = ["מפני", "דאי", "לא", "מפני", "איכא", "למיפרך"]) ∧
    (blemishTransfers a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ScabAndLichenForManAndBeast
