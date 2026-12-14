import VerifiedTalmud.Catalog
/-! 29a:13–15. The first flag marks a witness who heard the debtor admit before him, the second agreement between the two witnesses. Hearsay of an admission counts for nothing. Only when the two witnesses, examined separately, agree. -/
namespace Talmud.ExaminingWitnessesOneByOne
open Catalog

def paragraph13 : List String := ["מתני׳", "כיצד", "בודקים", "את", "העדים", "היו", "מכניסין", "אותן", "לחדר", "ומאיימין", "עליהן", "ומוציאין", "את", "כל", "האדם", "לחוץ", "ומשיירין", "את", "הגדול", "שבהן"]
def paragraph14 : List String := ["ואומרים", "לו", "אמור", "היאך", "אתה", "יודע", "שזה", "חייב", "לזה", "אם", "אמר", "הוא", "אמר", "לי", "שאני", "חייב", "לו", "איש", "פלוני", "אמר", "לי", "שהוא", "חייב", "לו", "לא", "אמר", "כלום", "עד", "שיאמר", "בפנינו", "הודה", "לו", "שהוא", "חייב", "לו", "מאתים", "זוז"]
def paragraph15 : List String := ["ואחר", "כך", "מכניסין", "את", "השני", "ובודקין", "אותו", "אם", "נמצאו", "דבריהן", "מכוונין", "נושאין", "ונותנין", "בדבר"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev testimonyHolds (heardAdmissionThemselves consistent : Bool) := heardAdmissionThemselves && consistent

theorem textualCase (c : Bool) :
    ((words.drop 47).take 5 = ["עד", "שיאמר", "בפנינו", "הודה", "לו"]) ∧
    (testimonyHolds false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    ((words.drop 64).take 7 = ["אם", "נמצאו", "דבריהן", "מכוונין", "נושאין", "ונותנין", "בדבר"]) ∧
    (testimonyHolds s false = false ∧ testimonyHolds true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ExaminingWitnessesOneByOne
