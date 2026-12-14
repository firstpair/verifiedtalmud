import VerifiedTalmud.Catalog
/-! 51b:12–13. The first flag marks a poor traveller; the second is false because the rule is not yet extended. The second flag is true: poor and rich are alike. -/
namespace Talmud.PoorAndRichAlike
open Catalog

def paragraph12 : List String := ["והנך", "עשירים", "נינהו", "אלמא", "כל", "במקום", "פלוני", "עני", "אין", "עשיר", "לא", "ש\"מ"]
def paragraph13 : List String := ["מתני", "ליה", "רב", "חייא", "בר", "אשי", "לחייא", "בר", "רב", "קמיה", "דרב", "אחד", "עני", "ואחד", "עשיר", "א\"ל", "רב", "סיים", "בה", "נמי", "הלכה", "כר'", "יהודה"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayDeclare (poor bothAlike : Bool) := poor || bothAlike

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 14).take 4 = ["רב", "חייא", "בר", "אשי"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 18).take 3 = ["לחייא", "בר", "רב"]) else
  if p = «rav» then decide ((words.drop 21).take 2 = ["קמיה", "דרב"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 4 = ["עני", "אין", "עשיר", "לא"]) ∧
    (mayDeclare p false = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     inPassage «rav» = true ∧
     (words.drop 23).take 4 = ["אחד", "עני", "ואחד", "עשיר"]) ∧
    (mayDeclare p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PoorAndRichAlike
