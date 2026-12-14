import VerifiedTalmud.Catalog
/-! 8a:5–7. The flags mark a festival and a symptom. From “but on the day” Abaye learns there is a day one examines and a day one does not, such as a festival. The flags mark daytime and a festival. Since Abaye takes the condition from “but”, he uses “on the day” to exclude examination at night; Rava reads the whole phrase as superfluous. -/
namespace Talmud.ADayYouExamineAndADayYouDoNot
open Catalog

def paragraph5 : List String := ["מאי", "משמע", "אמר", "אביי", "א\"כ", "ליכתוב", "רחמנא", "ביום", "מאי", "וביום", "שמע", "מינה", "יש", "יום", "שאתה", "רואה", "בו", "ויש", "יום", "שאי", "אתה", "רואה", "בו"]
def paragraph6 : List String := ["רבא", "אמר", "כולה", "קרא", "יתירא", "הוא", "דא\"כ", "לכתוב", "רחמנא", "ובהראות", "מאי", "וביום", "שמע", "מינה", "יש", "יום", "שאתה", "רואה", "בו", "ויש", "יום", "שאי", "אתה", "רואה", "בו"]
def paragraph7 : List String := ["ואביי", "ההוא", "מיבעי", "ליה", "ביום", "ולא", "בלילה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev examineNow (festival symptom : Bool) := symptom && !festival
abbrev examineAt (daytime festival : Bool) := daytime && !festival

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 23).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 7 = ["שמע", "מינה", "יש", "יום", "שאתה", "רואה", "בו"]) ∧
    (examineNow false true = true ∧ examineNow true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 52).take 3 = ["ביום", "ולא", "בלילה"]) ∧
    (examineAt true false = true ∧ examineAt false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ADayYouExamineAndADayYouDoNot
