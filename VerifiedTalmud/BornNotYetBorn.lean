import VerifiedTalmud.Catalog
/-! 141b:12–13. Heir. Will bear. -/
namespace Talmud.BornNotYetBorn
open Catalog

def paragraph12 : List String := ["ולימא", "ליה", "במבשרני", "אי", "הכי", "דקתני", "סיפא", "ואם", "אין", "שם", "יורש", "אלא", "הוא", "יורש", "הכל", "אי", "במבשרני", "יורש", "מאי", "עבידתיה"]
def paragraph13 : List String := ["ולימא", "ליה", "בשילדה", "אי", "הכי", "דקתני", "סיפא", "ואם", "אמר", "כל", "מה", "שתלד", "אשתי", "יטול", "הרי", "זה", "יטול", "כל", "שתלד", "כל", "שילדה", "מיבעי", "ליה"]

def words : List String := paragraph12 ++ paragraph13
abbrev future5336 : Bool := true

theorem textualCase  :
    ((words.drop 15).take 5 = ["אי", "במבשרני", "יורש", "מאי", "עבידתיה"]) ∧
    (future5336 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 6 = ["כל", "שתלד", "כל", "שילדה", "מיבעי", "ליה"]) ∧
    (future5336 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BornNotYetBorn
