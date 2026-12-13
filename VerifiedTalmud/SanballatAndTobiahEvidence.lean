import VerifiedTalmud.Catalog
/-! 70a:3. The verse naming Sanballat supplies Tobiah’s status. The argument also needs the marriage testimony even with the legal premise granted. Even with both reports in place the conclusion of this argument depends on the particular legal view ascribed to its author. -/
namespace Talmud.SanballatAndTobiahEvidence
open Catalog

def words : List String := ["ממזרי", "מנלן", "דכתיב", "(נחמיה", "ב,", "י)", "וישמע", "סנבלט", "החרוני", "וטוביה", "העבד", "העמוני", "וכתיב", "(נחמיה", "ו,", "יח)", "כי", "רבים", "ביהודה", "בעלי", "שבועה", "לו", "כי", "חתן", "הוא", "לשכניה", "בן", "ארח", "ויהוחנן", "בנו", "לקח", "את", "בת", "משלם", "בן", "ברכיה", "קסבר", "עובד", "כוכבים", "ועבד", "הבא", "על", "בת", "ישראל", "הולד", "ממזר"]

def argument (status marriage premise : Bool) := status && marriage && premise

def inPassage (p : Person) : Bool :=
  if p = «sanballat» then decide ((words.drop 7).take 1 = ["סנבלט"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «sanballat» = true ∧
     (words.drop 6).take 6 = ["וישמע", "סנבלט", "החרוני", "וטוביה", "העבד", "העמוני"] ∧
     (words.drop 22).take 6 = ["כי", "חתן", "הוא", "לשכניה", "בן", "ארח"]) ∧
    (argument true m true = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (p : Bool) :
    (inPassage «sanballat» = true ∧
     (words.drop 36).take 10 = ["קסבר", "עובד", "כוכבים", "ועבד", "הבא", "על", "בת", "ישראל", "הולד", "ממזר"]) ∧
    (argument true true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SanballatAndTobiahEvidence
