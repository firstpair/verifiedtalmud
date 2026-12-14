import VerifiedTalmud.Catalog
/-! 23a:2–5. The first flag says the verse speaks of an intoxicating drink, the second that the wine is taken in a stew. The verse might mean wine eaten in anigeron, which Rabba bar Shmuel describes as a beet stew with wine; then it would not prove that drinking is eating. It says “strong drink”, something that intoxicates; wine in a stew does not intoxicate, so the verse speaks of drinking wine and calls it eating. -/
namespace Talmud.WineIsDrinkingCountedAsEating
open Catalog

def paragraph2 : List String := ["ודלמא", "על", "ידי", "אניגרון", "דאמר", "רבה", "בר", "שמואל", "אניגרון", "מיא", "דסילקי", "אכסיגרון", "מיא", "דכולהו", "סילקי"]
def paragraph3 : List String := ["אלא", "אמר", "רב", "אחא", "בר", "יעקב", "מהכא", "(דברים", "יד,", "כו)", "ונתתה", "הכסף", "בכל", "אשר", "תאוה", "נפשך", "בבקר", "ובצאן", "וביין", "ובשכר", "יין", "חמרא", "הוא", "וכתיב", "ואכלת"]
def paragraph4 : List String := ["ודלמא", "ה\"נ", "על", "ידי", "אניגרון"]
def paragraph5 : List String := ["שכר", "כתיב", "מידי", "דמשכר"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev drinkingIsEating (intoxicating viaStew : Bool) : Bool := intoxicating && !viaStew

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-shmuel» then decide ((words.drop 4).take 4 = ["דאמר", "רבה", "בר", "שמואל"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 16).take 5 = ["אמר", "רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 0).take 4 = ["ודלמא", "על", "ידי", "אניגרון"]) ∧
    (drinkingIsEating i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 45).take 4 = ["שכר", "כתיב", "מידי", "דמשכר"]) ∧
    (drinkingIsEating true false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.WineIsDrinkingCountedAsEating
