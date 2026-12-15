import VerifiedTalmud.Catalog
/-! 6a:1–2. The flags mark that he claims he paid before the term and that each row of the wall had its own term of payment. The question is whether the argument “why would I lie” works against the presumption that a debt is not paid before its term. The Gemara answers that each course of the wall was itself a term of payment, so a claim of payment then is not against a presumption. -/
namespace Talmud.WhyWouldILieAgainstAPresumption
open Catalog

def paragraph1 : List String := ["או", "דילמא", "במקום", "חזקה", "לא", "אמרינן", "מה", "לי", "לשקר", "תא", "שמע", "בחזקת", "שנתן", "עד", "שיביא", "ראיה", "שלא", "נתן"]
def paragraph2 : List String := ["היכי", "דמי", "אילימא", "שתבעו", "לאחר", "זמן", "ואמר", "לו", "פרעתיך", "בזמני", "פשיטא", "אלא", "לאו", "דאמר", "ליה", "פרעתיך", "בתוך", "זמני", "אלמא", "אפילו", "במקום", "חזקה", "אמרינן", "מה", "לי", "לשקר", "שאני", "הכא", "דכל", "שפא", "ושפא", "זמניה", "הוא"]

def words : List String := paragraph1 ++ paragraph2
abbrev believed (claimsWithinTerm eachRowItsTerm : Bool) : Bool := !claimsWithinTerm || eachRowItsTerm

theorem textualCase (r : Bool) :
    ((words.drop 0).take 9 = ["או", "דילמא", "במקום", "חזקה", "לא", "אמרינן", "מה", "לי", "לשקר"]) ∧
    (believed false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (x : Bool) :
    ((words.drop 44).take 7 = ["שאני", "הכא", "דכל", "שפא", "ושפא", "זמניה", "הוא"]) ∧
    (believed true true = true ∧ believed true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.WhyWouldILieAgainstAPresumption
