import VerifiedTalmud.Catalog
/-! 5b:14–15. The verse lists seven species, and Rav Ḥanin says the whole verse is stated for measures. The first flag marks entering the house, the second wearing the clothes. Clothes carried on the shoulders become impure at once; worn clothes wait for the time of eating a measure of wheat bread, the measure taken from the word wheat. -/
namespace Talmud.MeasuresInTheVerseOfTheLand
open Catalog

def paragraph14 : List String := ["שיעורין", "דאורייתא", "נינהו", "דכתיב", "(דברים", "ח,", "ח)", "ארץ", "חטה", "ושעורה", "וגפן", "ותאנה", "ורמון", "ארץ", "זית", "שמן", "ודבש", "ואמר", "רב", "חנין", "כל", "הפסוק", "הזה", "לשיעורין", "נאמר"]
def paragraph15 : List String := ["חטה", "לבית", "המנוגע", "דתנן", "הנכנס", "לבית", "המנוגע", "וכליו", "על", "כתפיו", "וסנדליו", "וטבעותיו", "בידו", "הוא", "והן", "טמאין", "מיד"]

def words : List String := paragraph14 ++ paragraph15
abbrev species : List String := ["wheat", "barley", "vine", "fig", "pomegranate", "olive oil", "honey"]
abbrev clothesImpureAtOnce (entered wearing : Bool) : Bool := entered && !wearing

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hanin» then decide ((words.drop 18).take 2 = ["רב", "חנין"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-hanin» = true ∧
     (words.drop 7).take 10 = ["ארץ", "חטה", "ושעורה", "וגפן", "ותאנה", "ורמון", "ארץ", "זית", "שמן", "ודבש"]) ∧
    (species.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rebbi-hanin» = true ∧
     (words.drop 32).take 3 = ["וכליו", "על", "כתפיו"]) ∧
    (clothesImpureAtOnce true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.MeasuresInTheVerseOfTheLand
