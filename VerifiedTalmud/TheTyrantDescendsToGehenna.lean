import VerifiedTalmud.Catalog
/-! 149b:14–15. The first flag reads “eleinu nimshalta” as come to rule, the second records the Divine Voice that told him to go down. The king is not named here, so he is not linked. That he had come to rule over them, as Rav Yehuda says in Rav’s name. -/
namespace Talmud.TheTyrantDescendsToGehenna
open Catalog

def paragraph14 : List String := ["ואמר", "רב", "יהודה", "אמר", "רב", "בשעה", "שירד", "אותו", "רשע", "לגיהנם", "רעשו", "כל", "יורדי", "גיהנם", "אמרו", "שמא", "למשול", "עליהם", "הוא", "בא", "או", "ליחלות", "כמותם", "הוא", "בא", "שנאמר", "(ישעיהו", "יד,", "י)", "גם", "אתה", "חולית", "כמונו", "אלינו", "נמשלת", "יצאתה", "ב\"ק", "ואמרה", "(יחזקאל", "לב,", "יט)", "ממי", "נעמת", "רדה", "והשכבה", "את", "ערלים"]
def paragraph15 : List String := ["(ישעיהו", "יד,", "ד)", "איך", "שבת", "נוגש", "שבתה", "מדהבה", "א\"ר", "יהודה", "אמר", "רב", "שבתה", "אומה", "זו", "שאמרה"]

def words : List String := paragraph14 ++ paragraph15
abbrev rulesThem (cameToRule voiceSaysGoDown : Bool) := cameToRule && !voiceSaysGoDown

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 4 = ["יהודה", "אמר", "רב", "בשעה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "בשעה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 43).take 4 = ["רדה", "והשכבה", "את", "ערלים"]) ∧
    (rulesThem r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 33).take 2 = ["אלינו", "נמשלת"]) ∧
    (rulesThem true false = true ∧ rulesThem false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTyrantDescendsToGehenna
