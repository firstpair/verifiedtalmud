import VerifiedTalmud.Catalog
/-! 76a:13–14. The flags mark wine taken in a sauce and a verse that calls drinking eating. Rabba bar Shmuel explains anigron as beet juice mixed with wine; wine eaten in such a sauce is eating, so that proof shows nothing about drinking. Strong drink is a drink, and the Torah calls it “and you shall eat”, so drinking is included in eating even without a sauce. -/
namespace Talmud.DrinkingCountedAsEating
open Catalog

def paragraph13 : List String := ["ממאי", "ודילמא", "דאכליה", "על", "ידי", "אניגרון", "דאמר", "רבה", "בר", "שמואל", "אניגרון", "מיא", "דסילקא", "אכסיגרון", "מיא", "דכולהו", "שלקי"]
def paragraph14 : List String := ["אלא", "אמר", "רב", "אחא", "בר", "יעקב", "מהכא", "(דברים", "יד,", "כו)", "ונתתה", "הכסף", "בכל", "אשר", "תאוה", "נפשך", "בבקר", "ובצאן", "ביין", "ובשכר", "שכר", "שתיה", "הוא", "וקרייה", "רחמנא", "ואכלת"]

def words : List String := paragraph13 ++ paragraph14
abbrev countsAsEating (inSauce verseCallsItEating : Bool) : Bool := inSauce || verseCallsItEating

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-shmuel» then decide ((words.drop 7).take 3 = ["רבה", "בר", "שמואל"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 19).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 10).take 3 = ["אניגרון", "מיא", "דסילקא"]) ∧
    (countsAsEating true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbah-bar-shmuel» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 37).take 6 = ["שכר", "שתיה", "הוא", "וקרייה", "רחמנא", "ואכלת"]) ∧
    (countsAsEating s true = true ∧ countsAsEating false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DrinkingCountedAsEating
