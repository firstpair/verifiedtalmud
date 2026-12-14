import VerifiedTalmud.Catalog
/-! 28a:5–8. The flags record that the service is complete and that a non-priest who performs it is liable to death. On this reading only such a service needs a lottery. The first flag says there is another reason the mishna mentions only slaughter, the second that arranging the logs is the first service of the day. The mishna prefers to teach slaughter, which cannot be remedied if done at night, so its silence about the logs proves nothing. -/
namespace Talmud.SlaughterTimeAndTheLogs
open Catalog

def paragraph5 : List String := ["למימרא", "דעבודה", "תמה", "וזר", "חייב", "עליה", "מיתה", "בעיא", "פייס", "אין", "זר", "חייב", "עליה", "מיתה", "לא", "בעיא", "פייס", "והרי", "שחיטה", "שאני", "שחיטה", "דתחילת", "עבודה", "דיממא", "היא"]
def paragraph6 : List String := ["למימרא", "דעבודה", "תמה", "בעי", "פייס", "עבודה", "שיש", "אחריה", "עבודה", "לא", "בעי", "פייס", "והרי", "אברים", "ופדרים", "סוף", "עבודה", "דיממא", "היא", "הרי", "תרומת", "הדשן", "משום", "מעשה", "שהיה"]
def paragraph7 : List String := ["אמר", "מר", "זוטרא", "ואיתימא", "רב", "אשי", "אף", "אנן", "נמי", "תנינא", "אמר", "להם", "הממונה", "צאו", "וראו", "אם", "הגיע", "זמן", "השחיטה", "ואילו", "זמן", "סידור", "גזירי", "עצים", "לא", "קתני"]
def paragraph8 : List String := ["הך", "דלית", "לה", "תקנתא", "קתני", "הך", "דאית", "לה", "תקנתא", "לא", "קתני"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev lotteryNeeded (complete deathPenalty : Bool) := complete && deathPenalty
abbrev omissionProves (otherReason logsFirst : Bool) := !otherReason && logsFirst

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 50).take 4 = ["אמר", "מר", "זוטרא", "ואיתימא"]) else
  if p = «rav-ashi» then decide ((words.drop 53).take 3 = ["ואיתימא", "רב", "אשי"]) else
  false

theorem textualCase (c d : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 9 = ["למימרא", "דעבודה", "תמה", "וזר", "חייב", "עליה", "מיתה", "בעיא", "פייס"]) ∧
    (lotteryNeeded c d = true ↔ c = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

theorem consequence (l : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 76).take 5 = ["הך", "דלית", "לה", "תקנתא", "קתני"]) ∧
    (omissionProves true l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SlaughterTimeAndTheLogs
