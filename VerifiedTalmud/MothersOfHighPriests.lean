import VerifiedTalmud.Catalog
/-! 11a:11–12. The flags mark that her son is High Priest and that an exile depends on his death. Only then has she reason to provide food and clothing, so that the exiles not pray for his death. The Gemara cites three verses that mention the death of the High Priest. The Amora who cites them stays unnamed, per the rule for Rav Kahana. -/
namespace Talmud.MothersOfHighPriests
open Catalog

def paragraph11 : List String := ["לפיכך", "אימותיהן", "של", "כהנים", "מספקות", "להן", "מחיה", "וכסות", "כדי", "שלא", "יתפללו", "על", "בניהם", "שימותו:"]
def paragraph12 : List String := ["גמ׳", "מנא", "הני", "מילי", "אמר", "רב", "כהנא", "דאמר", "קרא", "(במדבר", "לה,", "כה)", "וישב", "בה", "עד", "מות", "הכהן", "הגדול", "וכתיב", "(במדבר", "לה,", "כח)", "כי", "בעיר", "מקלטו", "ישב", "עד", "מות", "הכהן", "הגדול", "וכתיב", "(במדבר", "לה,", "כח)", "ואחרי", "מות", "הכהן", "הגדול"]

def words : List String := paragraph11 ++ paragraph12
abbrev mothersProvide (sonIsHighPriest exileAlive : Bool) : Bool := sonIsHighPriest && exileAlive
abbrev highPriestVerses : List String := ["and he shall dwell therein until the death of the High Priest", "in his city of refuge he shall dwell until the death of the High Priest", "and after the death of the High Priest"]

theorem textualCase (e : Bool) :
    ((words.drop 8).take 5 = ["כדי", "שלא", "יתפללו", "על", "בניהם"]) ∧
    (mothersProvide true true = true ∧ mothersProvide false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    ((words.drop 26).take 6 = ["וישב", "בה", "עד", "מות", "הכהן", "הגדול"]) ∧
    (highPriestVerses.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MothersOfHighPriests
