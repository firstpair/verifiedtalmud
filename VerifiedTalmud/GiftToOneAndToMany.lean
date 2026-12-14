import VerifiedTalmud.Catalog
/-! 143a:12–13. Half to the individual and half to the group. The “Rabbi” whom Rav Yitzḥak bar Yosef quotes is left unnamed. The first flag marks parties named separately, the second that one party only assisted the other; then the split is not by halves. -/
namespace Talmud.GiftToOneAndToMany
open Catalog

def paragraph12 : List String := ["איני", "והא", "עובדא", "הוה", "בנהרדעא", "ואגביה", "שמואל", "פלגא", "בטבריא", "ואגביה", "רבי", "יוחנן", "פלגא", "ותו", "כי", "אתא", "רב", "יצחק", "בר", "יוסף", "אמר", "ההוא", "דמי", "כלילא", "דשדו", "דבי", "מלכא", "אאבולי", "ואאיסטרוגי", "אמר", "רבי", "ניתבו", "אבולי", "פלגא", "ואיסטרוגי", "פלגא"]
def paragraph13 : List String := ["הכי", "השתא", "התם", "מעיקרא", "כי", "הוו", "כתבי", "אאבולי", "הוו", "כתבי", "ואיסטרוגי", "הוו", "מסייעי", "בהדייהו", "וידע", "מלכא", "דהוו", "קא", "מסייעי", "השתא", "[מאי", "דקא", "כתבי]", "אאבולי", "ואאיסטרוגי", "למימרא", "דהני", "פלגא", "והני", "פלגא"]

def words : List String := paragraph12 ++ paragraph13
abbrev splitHalf (namedSeparately assisting : Bool) := namedSeparately && !assisting
abbrev individualShare (total : Nat) : Nat := total / 2

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 2 = ["ואגביה", "שמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["רבי", "יוחנן"]) else
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 16).take 4 = ["רב", "יצחק", "בר", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yitzhak-b-yosef» = true ∧
     (words.drop 5).take 3 = ["ואגביה", "שמואל", "פלגא"]) ∧
    (splitHalf true false = true ∧ individualShare 100 = 50) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yitzhak-b-yosef» = true ∧
     (words.drop 46).take 4 = ["ואיסטרוגי", "הוו", "מסייעי", "בהדייהו"]) ∧
    (splitHalf n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.GiftToOneAndToMany
