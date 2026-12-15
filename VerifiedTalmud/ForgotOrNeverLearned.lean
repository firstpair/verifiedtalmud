import VerifiedTalmud.Catalog
/-! 18a:7–8. The first flag says he may have forgotten, the second that he may never have learned. Either reason prompts the reading. The first flag says he learned, the second that he forgot. Forgetting is plausible, but one does not appoint one who never learned; the Gemara asks how the mishna can contemplate it. -/
namespace Talmud.ForgotOrNeverLearned
open Catalog

def paragraph7 : List String := ["מתני׳", "מסרו", "לו", "זקנים", "מזקני", "בית", "דין", "וקורין", "לפניו", "בסדר", "היום", "ואומרים", "לו", "אישי", "כהן", "גדול", "קרא", "אתה", "בפיך", "שמא", "שכחת", "או", "שמא", "לא", "למדת", "ערב", "יום", "כפורים", "שחרית", "מעמידין", "אותו", "בשער", "מזרח", "ומעבירין", "לפניו", "פרים", "ואילים", "וכבשים", "כדי", "שיהא", "מכיר", "ורגיל", "בעבודה", "כל", "שבעת", "הימים", "לא", "היו", "מונעין", "ממנו", "מאכל", "ומשתה", "ערב", "יוה\"כ", "עם", "חשיכה", "לא", "היו", "מניחין", "אותו", "לאכול", "הרבה", "מפני", "שהמאכל", "מביא", "את", "השינה"]
def paragraph8 : List String := ["גמ׳", "בשלמא", "שמא", "שכח", "לחיי", "אלא", "שמא", "לא", "למד", "מי", "מוקמינן", "כי", "האי", "גוונא"]

def words : List String := paragraph7 ++ paragraph8
abbrev elderReads (mayHaveForgotten neverLearned : Bool) : Bool := mayHaveForgotten || neverLearned
abbrev fitToAppoint (learned : Bool) (forgot : Bool) : Bool := learned

theorem textualCase (a b : Bool) :
    ((words.drop 16).take 9 = ["קרא", "אתה", "בפיך", "שמא", "שכחת", "או", "שמא", "לא", "למדת"]) ∧
    (elderReads a b = false ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 68).take 10 = ["בשלמא", "שמא", "שכח", "לחיי", "אלא", "שמא", "לא", "למד", "מי", "מוקמינן"]) ∧
    (fitToAppoint a b = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ForgotOrNeverLearned
