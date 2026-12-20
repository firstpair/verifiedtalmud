import VerifiedTalmud.Catalog
import VerifiedTalmud.AChangeInAuthorityAtBetrothal
/-! 13b:17. Use the modes from the Ketubot discussion. This comparison is between entry into ordinary betrothal and completion of the levirate bond. Only intercourse meets both tests. The continuation expressly denies completion through money or a document. The proof does not address preliminary effects of either act. -/
namespace Talmud.CompletingTheLevirateBond
open Catalog

def words : List String := ["והיבמה", "נקנית", "בביאה", "כו':", "בביאה", "מנלן", "אמר", "קרא"]
def context2ap2 : List String := ["וקונה", "את", "עצמה", "בגט", "ובמיתת", "הבעל", "היבמה", "נקנית", "בביאה", "וקונה", "את", "עצמה", "בחליצה", "ובמיתת", "היבם"]
def context14ap1 : List String := ["(דברים", "כה,", "ה)", "יבמה", "יבא", "עליה", "ולקחה", "לו", "לאשה", "ואימא", "לכולה", "מילתא", "כאשה", "לא", "סלקא", "דעתך", "דתניא", "יכול", "יהו", "כסף", "ושטר", "גומרים", "בה", "כדרך", "שהביאה", "גומרת", "בה", "תלמוד", "לומר", "(דברים", "כה,", "ה)", "ויבמה", "ביאה", "גומרת", "בה", "ואין", "כסף", "ושטר", "גומרים", "בה"]


open AChangeInAuthorityAtBetrothal
def completes (levir : Bool) (m : Mode) :=
  if levir then m == Mode.union else transferred true m

theorem question (m : Mode) :
    ((context2ap2.drop 6).take 3 = ["היבמה", "נקנית", "בביאה"] ∧
     (words.drop 0).take 4 = ["והיבמה", "נקנית", "בביאה", "כו':"]) ∧
    ((completes false m = true ∧ completes true m = true) ↔ m = Mode.union) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem limit (m : Mode) :
    ((context14ap1.drop 3).take 6 = ["יבמה", "יבא", "עליה", "ולקחה", "לו", "לאשה"] ∧
     (context14ap1.drop 33).take 8 = ["ביאה", "גומרת", "בה", "ואין", "כסף", "ושטר", "גומרים", "בה"] ∧
     (words.drop 4).take 4 = ["בביאה", "מנלן", "אמר", "קרא"]) ∧
    (completes false m ≠ completes true m ↔ m = Mode.money ∨ m = Mode.deed) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.CompletingTheLevirateBond
