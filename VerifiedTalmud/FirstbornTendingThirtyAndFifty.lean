import VerifiedTalmud.Catalog
/-! 26b:13–15. The flag says the firstborn is a large animal (ox). Rava reads “you shall do” as adding a further period for the ox beyond the thirty days of the sheep; the length, fifty days, comes from the mishna. The Gemara answers the challenge “say sixty” that the verse left the length to the Sages, who fixed fifty; the definition records fifty, less than the sixty proposed. -/
namespace Talmud.FirstbornTendingThirtyAndFifty
open Catalog

def paragraph13 : List String := ["אלא", "אמר", "רבא", "אמר", "קרא", "תעשה", "הוסיף", "לך", "הכתוב", "עשייה", "אחרת", "בשורך"]
def paragraph14 : List String := ["ואימא", "שיתין", "לא", "מסרך", "הכתוב", "אלא", "לחכמים:"]
def paragraph15 : List String := ["תניא", "נמי", "הכי", "בכור", "בניך", "תתן", "לי", "כן", "תעשה", "לצאנך", "יכול", "אף", "לשורך", "תלמוד", "לומר", "תעשה", "הוסיף", "לך", "הכתוב", "עשייה", "אחרת", "בשורך", "לא", "מסרך", "הכתוב", "אלא", "לחכמים"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev tendDays (large : Bool) : Nat := if large then 50 else 30

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 4 = ["אמר", "רבא", "אמר", "קרא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 5).take 7 = ["תעשה", "הוסיף", "לך", "הכתוב", "עשייה", "אחרת", "בשורך"]) ∧
    (tendDays true = tendDays false + 20) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 12).take 7 = ["ואימא", "שיתין", "לא", "מסרך", "הכתוב", "אלא", "לחכמים:"]) ∧
    (tendDays true < 60 ∧ tendDays true = 50) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstbornTendingThirtyAndFifty
