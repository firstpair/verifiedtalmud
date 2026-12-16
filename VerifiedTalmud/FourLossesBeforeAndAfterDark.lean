import VerifiedTalmud.Catalog
/-! 35a:11. Use the four cases of distance, burial by debris, burning and impure teruma. Assume each removes access or eligibility before the residence is established. For an otherwise effective eiruv all four later losses leave its effect intact. Only the two definite time periods in the text are considered. -/
namespace Talmud.FourLossesBeforeAndAfterDark
open Catalog

def words : List String := ["מתני׳", "נתגלגל", "חוץ", "לתחום", "נפל", "עליו", "גל", "או", "נשרף", "תרומה", "ונטמאת", "מבעוד", "יום", "אינו", "עירוב", "משחשיכה", "הרי", "זה", "עירוב"]

inductive Loss166 where | distance | rubble | fire | impurity deriving DecidableEq
abbrev valid166 (loss : Loss166) (afterDark : Bool) := match loss with
  | .distance | .rubble | .fire | .impurity => afterDark

theorem textualCase (x : Loss166) :
    ((words.drop 1).take 14 = ["נתגלגל", "חוץ", "לתחום", "נפל", "עליו", "גל", "או", "נשרף", "תרומה", "ונטמאת", "מבעוד", "יום", "אינו", "עירוב"]) ∧
    (valid166 x false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> rfl

theorem consequence (x y : Loss166) :
    ((words.drop 15).take 4 = ["משחשיכה", "הרי", "זה", "עירוב"]) ∧
    (valid166 x true = true ∧ valid166 x true = valid166 y true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.FourLossesBeforeAndAfterDark
