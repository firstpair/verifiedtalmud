import VerifiedTalmud.Catalog
/-! 105a:11–12. Count visits and days over the same period. A visit every day leaves none unvisited. The flags mark making the round and noticing the burst pipe. The story credits both. -/
namespace Talmud.DailyFieldInspection
open Catalog

def paragraph11 : List String := ["אביי", "הוה", "סייר", "נכסיה", "כל", "יומא", "ויומא", "יומא", "חד", "פגע", "באריסיה", "דדרי", "פתכא", "דאופי", "אמר", "ליה", "הני", "להיכא", "אמר", "ליה", "לבי", "מר", "אמר", "ליה", "כבר", "קדמוך", "רבנן"]
def paragraph12 : List String := ["רב", "אסי", "הוה", "סייר", "נכסיה", "כל", "יומא", "אמר", "היכא", "נינהו", "כל", "הני", "אסתירי", "דמר", "שמואל", "יומא", "חד", "חזא", "צינורא", "דבדקא", "בארעיה", "שקליה", "לגלימיה", "כרכיה", "אותביה", "בגוה", "רמא", "קלא", "אתו", "אינשי", "סכרוה", "אשכחתינהו", "לכולהו", "איסתרי", "דמר", "שמואל:"]

def words : List String := paragraph11 ++ paragraph12
abbrev lossAverted (inspected noticed : Bool) := inspected && noticed

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  if p = «rav-assi» then decide ((words.drop 28).take 1 = ["אסי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 41).take 1 = ["שמואל"]) else
  false

theorem textualCase (visits days : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 7 = ["אביי", "הוה", "סייר", "נכסיה", "כל", "יומא", "ויומא"]) ∧
    (visits = days → days - visits = 0) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (i n : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 44).take 4 = ["חזא", "צינורא", "דבדקא", "בארעיה"]) ∧
    (lossAverted i n = true ↔ i = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases n <;> decide

end Talmud.DailyFieldInspection
