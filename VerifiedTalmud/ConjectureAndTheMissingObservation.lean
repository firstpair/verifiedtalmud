import VerifiedTalmud.Catalog
/-! 37b:2. Separate pursuit and aftermath from the unobserved act. Equal observations under both hypothetical histories are enough to show why the observed facts alone do not identify the act. The baraita disallows conjectural testimony. Assume the two hypothetical histories agree on both reported circumstances. No function of those inputs can recover both truth values. -/
namespace Talmud.ConjectureAndTheMissingObservation
open Catalog

def words : List String := ["גמ׳", "ת\"ר", "כיצד", "מאומד", "אומר", "להן", "שמא", "כך", "ראיתם", "שרץ", "אחר", "חבירו", "לחורבה", "ורצתם", "אחריו", "ומצאתם", "סייף", "בידו", "ודמו", "מטפטף", "והרוג", "מפרפר", "אם", "כך", "ראיתם", "לא", "ראיתם", "כלום"]

abbrev identical1710 (p a _act : Bool) := (p,a)

theorem textualCase (p a : Bool) :
    ((words.drop 2).take 2 = ["כיצד", "מאומד"] ∧
     (words.drop 22).take 6 = ["אם", "כך", "ראיתם", "לא", "ראיתם", "כלום"]) ∧
    (identical1710 p a true = identical1710 p a false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem consequence  :
    ((words.drop 22).take 6 = ["אם", "כך", "ראיתם", "לא", "ראיתם", "כלום"]) ∧
    (¬ ∃ f : Bool × Bool → Bool, ∀ b, f (identical1710 true true b) = b) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; exact Bool.false_ne_true ((h false).symm.trans (h true))

end Talmud.ConjectureAndTheMissingObservation
