import VerifiedTalmud.Catalog
/-! 90b:14–17. The flags mark that the striking object can be examined by the court and by the witnesses. The reply, given in the name written as an abbreviation for Rabbi Akiva, requires only that the witnesses saw the object. A case seen by witnesses but not by the court separates the two. -/
namespace Talmud.FistGivenToWitnesses
open Catalog

def paragraph14 : List String := ["והתניא", "(שמות", "כא,", "יח)", "והכה", "איש", "את", "רעהו", "באבן", "או", "באגרוף", "שמעון", "התימני", "אומר", "מה", "אגרוף", "מיוחד", "שמסור", "לעדה", "ולעדים", "אף", "כל", "שמסור", "לעדה", "ולעדים", "פרט", "לשיצתה", "מתחת", "יד", "העדים"]
def paragraph15 : List String := ["אמר", "לו", "ר\"ע", "וכי", "בפני", "ב\"ד", "הכהו", "שיודעין", "כמה", "הכהו", "ועל", "מה", "הכהו", "אם", "על", "שוקו", "או", "ציפר", "נפשו"]
def paragraph16 : List String := ["ועוד", "הרי", "שדחף", "את", "חבירו", "מראש", "הגג", "או", "מראש", "הבירה", "ומת", "בית", "דין", "הולכין", "אצל", "בירה", "או", "בירה", "הולכת", "אצל", "בית", "דין", "ועוד", "אם", "נפלה", "חוזר", "ובונה"]
def paragraph17 : List String := ["אלא", "מה", "אגרוף", "מיוחד", "שהוא", "מסור", "לעדים", "אף", "כל", "שהוא", "מסור", "לעדים"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev timniJudges (beforeCourt beforeWitnesses : Bool) := beforeCourt && beforeWitnesses
abbrev akivaJudges (beforeCourt beforeWitnesses : Bool) := beforeWitnesses

def inPassage (p : Person) : Bool :=
  if p = «shimon-hatimni» then decide ((words.drop 11).take 2 = ["שמעון", "התימני"]) else
  false

theorem textualCase (c w : Bool) :
    (inPassage «shimon-hatimni» = true ∧
     (words.drop 14).take 6 = ["מה", "אגרוף", "מיוחד", "שמסור", "לעדה", "ולעדים"]) ∧
    (timniJudges c w = true ↔ c = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

theorem consequence (c w : Bool) :
    (inPassage «shimon-hatimni» = true ∧
     (words.drop 77).take 11 = ["מה", "אגרוף", "מיוחד", "שהוא", "מסור", "לעדים", "אף", "כל", "שהוא", "מסור", "לעדים"]) ∧
    ((timniJudges c w = true → akivaJudges c w = true) ∧ akivaJudges false true = true ∧ timniJudges false true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

end Talmud.FistGivenToWitnesses
