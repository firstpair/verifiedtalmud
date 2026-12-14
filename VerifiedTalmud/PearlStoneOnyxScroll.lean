import VerifiedTalmud.Catalog
/-! 8b:5–8. Each answer makes the lesser thing a base for the greater: pearl, precious stone, onyx, Torah scroll. They had the Torah scroll and Israel with them, after thirty-two battles had not decided the matter. -/
namespace Talmud.PearlStoneOnyxScroll
open Catalog

def paragraph5 : List String := ["דכי", "אתא", "רב", "דימי", "אמר", "תלתין", "ותרין", "קרבי", "עבדו", "רומאי", "בהדי", "יונאי", "ולא", "יכלו", "להו", "עד", "דשתפינהו", "לישראל", "בהדייהו", "והכי", "אתנו", "בהדייהו", "אי", "מינן", "מלכי", "מנייכו", "הפרכי", "אי", "מנייכו", "מלכי", "מינן", "הפרכי"]
def paragraph6 : List String := ["ושלחו", "להו", "רומאי", "ליונאי", "עד", "האידנא", "עבידנא", "בקרבא", "השתא", "נעביד", "בדינא", "מרגלית", "ואבן", "טובה", "איזו", "מהן", "יעשה", "בסיס", "לחבירו", "שלחו", "להו", "מרגלית", "לאבן", "טובה"]
def paragraph7 : List String := ["אבן", "טובה", "(ואינך)", "איזו", "מהן", "יעשה", "בסיס", "לחבירו", "אבן", "טובה", "לאינך", "אינך", "וספר", "תורה", "איזו", "מהן", "יעשה", "בסיס", "לחבירו", "אינך", "לספר", "תורה"]
def paragraph8 : List String := ["שלחו", "להו", "[א\"כ]", "אנן", "ספר", "תורה", "גבן", "וישראל", "בהדן", "כפו", "להו", "עשרין", "ושית", "שנין", "קמו", "להו", "בהימנותייהו", "בהדי", "ישראל", "מכאן", "ואילך", "אישתעבדו", "בהו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev mustSubmit (holdsTorah israelWithThem : Bool) := holdsTorah && israelWithThem

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 2).take 2 = ["רב", "דימי"]) else
  false

theorem textualCase (pearl stone onyx scroll : Nat) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 53).take 3 = ["מרגלית", "לאבן", "טובה"] ∧
     (words.drop 64).take 3 = ["אבן", "טובה", "לאינך"] ∧
     (words.drop 75).take 3 = ["אינך", "לספר", "תורה"]) ∧
    (pearl < stone → stone < onyx → onyx < scroll → pearl < scroll) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t i : Bool) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 81).take 6 = ["אנן", "ספר", "תורה", "גבן", "וישראל", "בהדן"]) ∧
    (mustSubmit t i = true ↔ t = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases i <;> decide

end Talmud.PearlStoneOnyxScroll
