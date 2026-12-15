import VerifiedTalmud.Catalog
/-! 10a:16. The flags say the mark appeared after the Torah was given, that it arose by accident, and that Rabbi Shimon’s view is followed. The question assumes that on his view an accidental mark does not defile. ר׳ שמעון of the baraita is taken to be Rabbi Shimon bar Yoḥai. Like a zav, only marks from the giving of the Torah onward defile. -/
namespace Talmud.AccidentalMarksForRabbiShimon
open Catalog

def words : List String := ["ולרבי", "שמעון", "נגעי", "אונסין", "מי", "לא", "מטמו", "והא", "תניא", "(ויקרא", "יג,", "ב)", "אדם", "כי", "יהיה", "מן", "הדבור", "ואילך", "והלא", "דין", "הוא", "טמא", "בזב", "וטמא", "בנגעים", "מה", "זב", "מן", "הדבור", "ואילך", "אף", "נגעים", "מן", "הדבור", "ואילך"]

abbrev markDefiles (afterSpeech accidental shimonView : Bool) : Bool := afterSpeech && !(accidental && shimonView)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["ולרבי", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 7 = ["ולרבי", "שמעון", "נגעי", "אונסין", "מי", "לא", "מטמו"]) ∧
    (markDefiles true true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 25).take 10 = ["מה", "זב", "מן", "הדבור", "ואילך", "אף", "נגעים", "מן", "הדבור", "ואילך"]) ∧
    (markDefiles false a s = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

end Talmud.AccidentalMarksForRabbiShimon
