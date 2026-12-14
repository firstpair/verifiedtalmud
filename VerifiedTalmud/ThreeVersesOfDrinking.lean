import VerifiedTalmud.Catalog
/-! 19b:6. Three: “and he shall make the woman drink”, “and afterward he shall make the woman drink”, and the last “and he shall make her drink”. The number is a verse, counted from zero; the flag is the Rabbis’ view against Rabbi Shimon. The dispute turns on which verse fixes the order of drinking and the offering. -/
namespace Talmud.ThreeVersesOfDrinking
open Catalog

def words : List String := ["במאי", "קמיפלגי", "תלתא", "קראי", "כתיבי", "והשקה", "קמא", "ואחר", "ישקה", "והשקה", "בתרא"]

abbrev drinkingVerses : Nat := 3
abbrev drinksBeforeOffering (verseIndex : Nat) (rabbisView : Bool) : Bool := rabbisView && verseIndex < drinkingVerses

theorem textualCase  :
    ((words.drop 2).take 3 = ["תלתא", "קראי", "כתיבי"]) ∧
    (drinkingVerses = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 5).take 6 = ["והשקה", "קמא", "ואחר", "ישקה", "והשקה", "בתרא"]) ∧
    (drinksBeforeOffering 3 r = false ∧ drinksBeforeOffering 0 true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ThreeVersesOfDrinking
