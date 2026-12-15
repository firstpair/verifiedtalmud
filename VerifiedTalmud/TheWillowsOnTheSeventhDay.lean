import VerifiedTalmud.Catalog
/-! 43b:12–13. The branches arrive before Shabbat. Concealment under stones ends the first part of the account. Retrieval precedes the priests’ placement of the branches alongside the altar. -/
namespace Talmud.TheWillowsOnTheSeventhDay
open Catalog

def paragraph12 : List String := ["איתיביה", "לולב", "דוחה", "את", "השבת", "בתחלתו", "וערבה", "בסופו", "פעם", "אחת", "חל", "שביעי", "של", "ערבה", "להיות", "בשבת", "והביאו", "מרביות", "של", "ערבה", "מערב", "שבת", "והניחום", "בעזרה", "והכירו", "בהן", "בייתוסין", "ונטלום", "וכבשום", "תחת", "אבנים"]
def paragraph13 : List String := ["למחר", "הכירו", "בהן", "עמי", "הארץ", "ושמטום", "מתחת", "האבנים", "והביאום", "הכהנים", "וזקפום", "בצידי", "המזבח", "לפי", "שאין", "בייתוסין", "מודים", "שחיבוט", "ערבה", "דוחה", "את", "השבת"]

def words : List String := paragraph12 ++ paragraph13
inductive Event where | brought | hidden | retrieved | stood deriving DecidableEq
abbrev eve := [Event.brought,.hidden]
abbrev nextDay := [Event.retrieved,.stood]

theorem textualCase  :
    ((words.drop 16).take 6 = ["והביאו", "מרביות", "של", "ערבה", "מערב", "שבת"] ∧
     (words.drop 28).take 3 = ["וכבשום", "תחת", "אבנים"]) ∧
    (eve.getLast? = some .hidden ∧ (eve ++ nextDay).take 2 = [.brought,.hidden]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 3 = ["ושמטום", "מתחת", "האבנים"] ∧
     (words.drop 41).take 3 = ["וזקפום", "בצידי", "המזבח"]) ∧
    ((eve ++ nextDay).drop 2 = [.retrieved,.stood]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheWillowsOnTheSeventhDay
