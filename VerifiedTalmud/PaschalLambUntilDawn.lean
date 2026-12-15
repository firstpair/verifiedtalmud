import VerifiedTalmud.Catalog
/-! 9a:12–13. Mitzva 0 is burning fats and limbs, 1 the evening Shema, 2 eating the Paschal lamb; the flag marks the baraita. The mishna does not list eating the Paschal lamb. The baraita includes eating the Paschal lamb among the mitzvot performed until dawn. -/
namespace Talmud.PaschalLambUntilDawn
open Catalog

def paragraph12 : List String := ["ואילו", "אכילת", "פסחים", "לא", "קתני"]
def paragraph13 : List String := ["ורמינהי", "ק\"ש", "ערבית", "והלל", "בלילי", "פסחים", "ואכילת", "פסח", "מצותן", "עד", "שיעלה", "עמוד", "השחר"]

def words : List String := paragraph12 ++ paragraph13
abbrev untilDawn (mitzva : Nat) (baraitaView : Bool) : Bool := mitzva != 2 || baraitaView

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואילו", "אכילת", "פסחים", "לא", "קתני"]) ∧
    (untilDawn 2 false = false ∧ untilDawn 0 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 7 = ["ואכילת", "פסח", "מצותן", "עד", "שיעלה", "עמוד", "השחר"]) ∧
    (untilDawn 2 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PaschalLambUntilDawn
