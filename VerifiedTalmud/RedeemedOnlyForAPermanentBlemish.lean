import VerifiedTalmud.Catalog
/-! 33a:1–3. The first flag marks a blemished animal, the second a permanent blemish. The verse “any animal of which they may not bring an offering” speaks of blemished animals, which are redeemed. No: “of which they may not bring” means an animal never fit to be offered, excluding one that is unfit today but fit tomorrow. -/
namespace Talmud.RedeemedOnlyForAPermanentBlemish
open Catalog

def paragraph1 : List String := ["הא", "מה", "אני", "מקיים", "(ויקרא", "כז,", "יא)", "ואם", "[כל]", "בהמה", "אשר", "לא", "יקריבו", "ממנה", "קרבן", "לה'", "בבעלי", "מומין", "שיפדו"]
def paragraph2 : List String := ["יכול", "יפדו", "על", "מום", "עובר", "ת\"ל", "אשר", "לא", "יקריבו", "ממנה", "שאינה", "קריבה", "כל", "עיקר", "יצתה", "זו", "שאינה", "קריבה", "היום", "אלא", "למחר"]
def paragraph3 : List String := ["ואמר", "רחמנא", "עביד", "לה", "העמדה", "והערכה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev redeemable (blemished permanent : Bool) : Bool := blemished && permanent

theorem textualCase (p : Bool) :
    ((words.drop 16).take 3 = ["בבעלי", "מומין", "שיפדו"]) ∧
    (redeemable true true = true ∧ redeemable false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 19).take 5 = ["יכול", "יפדו", "על", "מום", "עובר"]) ∧
    (redeemable true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RedeemedOnlyForAPermanentBlemish
