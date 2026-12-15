import VerifiedTalmud.Catalog
/-! 23a:13–14. Rav Ashi reads the mishna as liable for potable drinks although the man swore only not to eat, which supports Shmuel’s view that drinking is included in eating. The first flag marks that view, the second a separate oath not to drink. Perhaps he said both oaths; then he is liable for drinking whether or not drinking is included in eating, and nothing follows. -/
namespace Talmud.DrinkingWithinAnOathNotToEat
open Catalog

def paragraph13 : List String := ["אמר", "רב", "אשי", "מתני'", "נמי", "דיקא", "שבועה", "שלא", "אוכל", "ואכל", "אוכלין", "שאין", "ראוין", "לאכילה", "ושתה", "משקין", "שאין", "ראוין", "לשתיה", "פטור", "הא", "ראוין", "חייב", "ואמאי", "הא", "שבועה", "שלא", "אוכל", "קאמר"]
def paragraph14 : List String := ["דלמא", "דאמר", "תרתי", "שבועה", "שלא", "אוכל", "שבועה", "שלא", "אשתה:"]

def words : List String := paragraph13 ++ paragraph14
abbrev liableForDrink (drinkIncluded saidDrinkOath : Bool) : Bool := drinkIncluded || saidDrinkOath

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 24).take 5 = ["הא", "שבועה", "שלא", "אוכל", "קאמר"]) ∧
    (liableForDrink true false = true ∧ liableForDrink false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 30).take 5 = ["דאמר", "תרתי", "שבועה", "שלא", "אוכל"]) ∧
    (liableForDrink d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DrinkingWithinAnOathNotToEat
