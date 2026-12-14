import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 42b:4–5. The first flag marks a Sabbath or festival, when the first blessing covers the later wine. On a weekday a second blessing is said in any case. The second flag marks a fresh decision to drink, which Abaye gives as his reason. The teaching he is asked about is cited only by an abbreviation and its author is not linked. -/
namespace Talmud.WineBlessingAfterTheMeal
open Catalog

def paragraph4 : List String := ["רבה", "בר", "מרי", "איקלע", "לבי", "רבא", "בחול", "חזייה", "דבריך", "לפני", "המזון", "והדר", "בריך", "לאחר", "המזון", "א\"ל", "יישר", "וכן", "אמר", "ריב\"ל"]
def paragraph5 : List String := ["רב", "יצחק", "בר", "יוסף", "איקלע", "לבי", "אביי", "בי\"ט", "חזייה", "דבריך", "אכל", "כסא", "וכסא", "א\"ל", "לא", "סבר", "לה", "מר", "להא", "דריב\"ל", "א\"ל", "נמלך", "אנא"]

def words : List String := paragraph4 ++ paragraph5
abbrev blessesAgain (festival newDecision : Bool) := !festival || newDecision

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-mari» then decide ((words.drop 0).take 3 = ["רבה", "בר", "מרי"]) else
  if p = «rava» then decide ((words.drop 5).take 1 = ["רבא"]) else
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 20).take 4 = ["רב", "יצחק", "בר", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 26).take 1 = ["אביי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbah-b-mari» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 6 = ["לפני", "המזון", "והדר", "בריך", "לאחר", "המזון"]) ∧
    (blessesAgain false n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbah-b-mari» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 41).take 2 = ["נמלך", "אנא"]) ∧
    (blessesAgain true n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.WineBlessingAfterTheMeal
