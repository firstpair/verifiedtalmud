import VerifiedTalmud.Catalog
/-! 31a:10–11. The flag records that his words reveal how the judges voted. Read the figure as twenty years and two. -/
namespace Talmud.SecretAfterTwentyTwoYears
open Catalog

def paragraph10 : List String := ["ומניין", "לכשיצא", "כו':", "תנו", "רבנן", "מניין", "לכשיצא", "לא", "יאמר", "הריני", "מזכה", "וחבירי", "מחייבין", "אבל", "מה", "אעשה", "שחבירי", "רבו", "עלי", "תלמוד", "לומר", "(ויקרא", "יט,", "טז)", "לא", "תלך", "רכיל", "בעמך", "ואומר", "(משלי", "יא,", "יג)", "הולך", "רכיל", "מגלה", "סוד"]
def paragraph11 : List String := ["ההוא", "תלמידא", "דנפיק", "עליה", "קלא", "דגלי", "מילתא", "דאיתמר", "בי", "מדרשא", "בתר", "עשרין", "ותרתין", "שנין", "אפקיה", "רב", "אמי", "מבי", "מדרשא", "אמר", "דין", "גלי", "רזיא:"]

def words : List String := paragraph10 ++ paragraph11
abbrev maySay (revealsVote : Bool) := !revealsVote

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 52).take 1 = ["אמי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 7).take 6 = ["לא", "יאמר", "הריני", "מזכה", "וחבירי", "מחייבין"]) ∧
    (maySay r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 46).take 4 = ["בתר", "עשרין", "ותרתין", "שנין"]) ∧
    (a = 20 → b = 2 → a + b = 22) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SecretAfterTwentyTwoYears
