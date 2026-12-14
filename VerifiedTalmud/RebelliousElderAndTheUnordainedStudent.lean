import VerifiedTalmud.Catalog
/-! 86b:18–19. The first flag says the man is an ordained elder, the second that he instructed others to act against the High Court. If he only taught as before he is exempt; if he instructed others to act, he is liable. A student who is not yet ordained is exempt even if he instructed others to act, so his stringency is his leniency. -/
namespace Talmud.RebelliousElderAndTheUnordainedStudent
open Catalog

def paragraph18 : List String := ["ואם", "לאו", "אלו", "ואלו", "באין", "לב\"ד", "הגדול", "שבלשכת", "הגזית", "שממנו", "יוצא", "תורה", "לכל", "ישראל", "שנאמר", "(דברים", "יז,", "י)", "מן", "המקום", "ההוא", "אשר", "יבחר", "ה'", "חזר", "לעירו", "שנה", "ולמד", "בדרך", "שהיה", "למד", "פטור", "ואם", "הורה", "לעשות", "חייב", "שנאמר", "(דברים", "יז,", "יב)", "והאיש", "אשר", "יעשה", "בזדון", "אינו", "חייב", "עד", "שיורה", "לעשות"]
def paragraph19 : List String := ["תלמיד", "שהורה", "לעשות", "פטור", "נמצא", "חומרו", "קולו:"]

def words : List String := paragraph18 ++ paragraph19
abbrev liable (ordained instructedToAct : Bool) : Bool := ordained && instructedToAct

theorem textualCase  :
    ((words.drop 32).take 4 = ["ואם", "הורה", "לעשות", "חייב"]) ∧
    (liable true true = true ∧ liable true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    ((words.drop 49).take 4 = ["תלמיד", "שהורה", "לעשות", "פטור"]) ∧
    (liable false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.RebelliousElderAndTheUnordainedStudent
