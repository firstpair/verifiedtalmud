import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 66b:6–8. The flags say the borrower was found drinking beer or searching for coins. Rav Pappa’s first test makes the transfer valid only in the first situation without the second. After Rav Aḥa of Difti’s objections the sign is whether the borrower is particular about his land; drinking beer, which may only calm his fear, no longer matters. -/
namespace Talmud.DrinkingBeerAndTheAsmakhta
open Catalog

def paragraph6 : List String := ["אמר", "רב", "פפא", "האי", "אסמכתא", "זימנין", "קניא", "וזימנין", "לא", "קניא", "אשכחיה", "דקא", "שתי", "שכרא", "קני", "דקא", "מהפך", "אזוזי", "לא", "קני"]
def paragraph7 : List String := ["א\"ל", "רב", "אחא", "מדפתי", "לרבינא", "דלמא", "לפכוחי", "פחדיה", "קא", "שתי", "אי", "נמי", "איניש", "אחרינא", "אסמכיה", "אזוזי", "אלא", "אמר", "רבינא", "אי", "קפיד", "בדמי", "ודאי", "קני"]
def paragraph8 : List String := ["אמר", "ליה", "רב", "אחא", "מדפתי", "לרבינא", "דלמא", "סבר", "כי", "היכי", "דלא", "תיתזיל", "ארעיה", "אלא", "אמר", "רב", "פפא", "אי", "קפיד", "בארעא", "ודאי", "קני"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev firstTest (drinkingBeer searchingCoins : Bool) : Bool := drinkingBeer && !searchingCoins
abbrev finalTest (caresAboutLand drinkingBeer : Bool) : Bool := caresAboutLand

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 4 = ["אמר", "רב", "פפא", "האי"]) else
  if p = «rav-aha-of-difti» then decide ((words.drop 20).take 4 = ["א\"ל", "רב", "אחא", "מדפתי"]) else
  if p = «ravina-(i)» then decide ((words.drop 36).take 3 = ["אלא", "אמר", "רבינא"]) else
  false

theorem textualCase (d s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 10).take 10 = ["אשכחיה", "דקא", "שתי", "שכרא", "קני", "דקא", "מהפך", "אזוזי", "לא", "קני"]) ∧
    (firstTest d s = true ↔ d = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

theorem consequence (c d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 57).take 9 = ["אלא", "אמר", "רב", "פפא", "אי", "קפיד", "בארעא", "ודאי", "קני"]) ∧
    (finalTest c d = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

end Talmud.DrinkingBeerAndTheAsmakhta
