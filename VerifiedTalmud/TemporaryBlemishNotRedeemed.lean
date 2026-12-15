import VerifiedTalmud.Catalog
/-! 37b:3–4. The flags mark a blemish and that the blemish is temporary. The verse speaks of blemished consecrated animals that are redeemed. Only an animal never fit to be offered is redeemed; one with a temporary blemish, unfit today but fit tomorrow, is excluded. -/
namespace Talmud.TemporaryBlemishNotRedeemed
open Catalog

def paragraph3 : List String := ["אתה", "אומר", "בבעלי", "מומין", "שנפדו", "הכתוב", "מדבר", "או", "אינו", "אלא", "בבהמה", "טמאה", "ממש", "כשהוא", "אומר", "ואם", "בבהמה", "הטמאה", "הרי", "בהמה", "טמאה", "אמור", "הא", "מה", "אני", "מקיים", "אשר", "לא", "יקריבו", "ממנה", "הוי", "אומר", "זה", "בעלי", "מומין", "שנפדו"]
def paragraph4 : List String := ["יכול", "יפדו", "על", "מום", "עובר", "ת\"ל", "אשר", "לא", "יקריבו", "ממנה", "קרבן", "לה'", "מי", "שאינה", "קריבה", "כל", "עיקר", "יצתה", "זו", "שאינה", "קריבה", "היום", "אלא", "למחר"]

def words : List String := paragraph3 ++ paragraph4
abbrev redeemable (blemished temporary : Bool) : Bool := blemished && !temporary

theorem textualCase  :
    ((words.drop 30).take 6 = ["הוי", "אומר", "זה", "בעלי", "מומין", "שנפדו"]) ∧
    (redeemable true false = true ∧ redeemable false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 53).take 7 = ["יצתה", "זו", "שאינה", "קריבה", "היום", "אלא", "למחר"]) ∧
    (redeemable true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TemporaryBlemishNotRedeemed
