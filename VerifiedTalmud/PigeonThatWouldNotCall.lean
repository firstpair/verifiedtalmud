import VerifiedTalmud.Catalog
/-! 139b:14–15. The flags mark the call “my master” and the call “my slave”. The one bird that refused the first and said the second was taken and slaughtered. Rav Kahana, who tells the story, is left unnamed because several sages bear the name. “Mere words” would dismiss the story. The corrected reading is that it was done by means of words. Rabbi Ḥanina, the source of the remark, is left unnamed. -/
namespace Talmud.PigeonThatWouldNotCall
open Catalog

def paragraph14 : List String := ["אמר", "רב", "כהנא", "לדידי", "חזיין", "וקיימן", "שיתסר", "דרי", "בפתי", "מילא", "והוה", "קרא", "קירי", "קירי", "הוה", "חד", "מינייהו", "דלא", "הוה", "קרי", "קירי", "קירי", "אמרה", "לה", "חברתה", "סומא", "אמרי", "קירי", "קירי", "אמרה", "סומא", "אמרי", "קירי", "בירי", "אתיוה", "ושחטוה"]
def paragraph15 : List String := ["א\"ר", "אשי", "אמר", "לי", "[ר']", "חנינא", "מילין", "מילין", "ס\"ד", "אלא", "אימא", "במילין:"]

def words : List String := paragraph14 ++ paragraph15
abbrev slaughtered (calledMyMaster calledMySlave : Bool) := !calledMyMaster && calledMySlave
abbrev accepted (mereWords doneByWords : Bool) := !mereWords && doneByWords

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 37).take 3 = ["אשי", "אמר", "לי"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 29).take 7 = ["אמרה", "סומא", "אמרי", "קירי", "בירי", "אתיוה", "ושחטוה"]) ∧
    (slaughtered m s = true ↔ m = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 41).take 3 = ["חנינא", "מילין", "מילין"]) ∧
    (accepted d true = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PigeonThatWouldNotCall
