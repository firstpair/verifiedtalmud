import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 167a:1. Rav Sherevya sends the wording to Abaye. On the stated drafting practice small coins would have been consolidated. If admitted, any unit cheaper than both remaining units would strictly lower the minimum claim. Apply the lesser-claim rule to the two readings. No exchange rate is assumed. The single explicit dinar survives unchanged. -/
namespace Talmud.AmbiguityInSixHundred
open Catalog

def words : List String := ["ומשוי", "להו", "זוזי", "מאי", "אמרת", "שית", "מאה", "איסתירי", "וזוזא", "(שית", "מאה", "זוזי", "וחד", "זוזא)", "יד", "בעל", "השטר", "על", "התחתונה"]

def context166bp8 : List String := ["ההוא", "דהוה", "כתב", "ביה", "שית", "מאה", "וזוזא", "שלחה", "רב", "שרביא", "קמיה", "דאביי", "שית", "מאה", "איסתירי", "וזוזא", "או", "דלמא", "שית", "מאה", "פריטי", "וזוזא", "אמר", "ליה", "דל", "פריטי", "דלא", "כתבי", "בשטרא", "דאסוכי", "מסכן", "להו"]
def total (unitValue dinar : Nat) := 600 * unitValue + dinar
def inPassage (p : Person) : Bool :=
  if p = «rav-sherevya» then decide ((context166bp8.drop 8).take 2 = ["רב", "שרביא"]) else
  if p = «abaye» then decide ((context166bp8.drop 11).take 1 = ["דאביי"]) else
  false

theorem textualCase (p a b d : Nat) :
    (inPassage «rav-sherevya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["ומשוי", "להו", "זוזי"]) ∧
    (((context166bp8.drop 24).take 5 = ["דל", "פריטי", "דלא", "כתבי", "בשטרא"]) ∧ (p < a → p < b → total p d < min (total a d) (total b d))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold total; omega

theorem consequence (a b d : Nat) :
    (inPassage «rav-sherevya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 4 = ["שית", "מאה", "איסתירי", "וזוזא"] ∧
     (words.drop 14).take 5 = ["יד", "בעל", "השטר", "על", "התחתונה"]) ∧
    (min (total a d) (total b d) = total (min a b) d) := by
  refine ⟨by decide, ?_⟩
  unfold total; omega

end Talmud.AmbiguityInSixHundred
