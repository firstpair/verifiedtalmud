import VerifiedTalmud.Catalog
/-! 34a:10–11. The first flag marks that thirty days passed, the second that he came back. Shmuel rules that reaching the bank is not coming back, so the condition for the divorce is met. The first flag marks a wish to cancel the bill, the second that his own condition was met. He wanted to fulfil his condition, not to cancel the bill, and the condition was not fulfilled, so his protest cannot void it. -/
namespace Talmud.StoppedAtTheFerry
open Catalog

def paragraph10 : List String := ["ואמר", "אביי", "מנא", "אמינא", "לה", "דההוא", "דאמר", "להו", "אי", "לא", "אתינא", "עד", "תלתין", "יומין", "ליהוי", "גיטא", "אתא", "ופסקיה", "מברא", "אמר", "להו", "חזו", "דאתאי", "חזו", "דאתאי", "ואמר", "שמואל", "לא", "שמיה", "מתיא"]
def paragraph11 : List String := ["ורבא", "אטו", "התם", "לבטולי", "גיטא", "בעי", "התם", "לקיומי", "תנאיה", "קא", "בעי", "והא", "לא", "איקיים", "תנאיה"]

def words : List String := paragraph10 ++ paragraph11
abbrev getEffective (deadlinePassed cameBack : Bool) : Bool := deadlinePassed && !cameBack
abbrev cancelsByProtest (wantsCancel conditionMet : Bool) : Bool := wantsCancel && conditionMet

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 26).take 1 = ["שמואל"]) else
  if p = «rava» then decide ((words.drop 30).take 1 = ["ורבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 27).take 3 = ["לא", "שמיה", "מתיא"]) ∧
    (getEffective true false = true ∧ getEffective false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 41).take 4 = ["והא", "לא", "איקיים", "תנאיה"]) ∧
    (cancelsByProtest w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.StoppedAtTheFerry
