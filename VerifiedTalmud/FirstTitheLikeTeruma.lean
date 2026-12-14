import VerifiedTalmud.Catalog
/-! 86a:2–3. The verse calls the tithe teruma. Rav Aḥa son of Rabba, who reports this, is not linked. The verses limit those to teruma itself. -/
namespace Talmud.FirstTitheLikeTeruma
open Catalog

def paragraph2 : List String := ["מ\"ט", "דר'", "מאיר", "אמר", "רב", "אחא", "בריה", "דרבה", "משמיה", "דגמרא", "(במדבר", "יח,", "כד)", "כי", "את", "מעשר", "בני", "ישראל", "אשר", "ירימו", "לה'", "תרומה", "מה", "תרומה", "אסורה", "לזרים", "אף", "מעשר", "ראשון", "אסור", "לזרים", "אי", "מה", "תרומה", "חייבין", "עליו", "מיתה", "וחומש", "אף", "מעשר", "חייבין", "עליו", "מיתה", "וחומש"]
def paragraph3 : List String := ["אמר", "קרא", "(ויקרא", "כב,", "ט)", "ומתו", "בו", "כי", "יחללוהו", "ויסף", "חמישיתו", "עליו", "בו", "ולא", "במעשר", "עליו", "ולא", "על", "מעשר", "ורבנן", "מה", "תרומה", "טובלת", "אף", "מעשר", "ראשון", "נמי", "טובל"]

def words : List String := paragraph2 ++ paragraph3
abbrev forbiddenToNonPriest (comparedToTeruma meirReading : Bool) := comparedToTeruma && meirReading
abbrev deathAndFifth (isTeruma eatenByNonPriest : Bool) := isTeruma && eatenByNonPriest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 22).take 9 = ["מה", "תרומה", "אסורה", "לזרים", "אף", "מעשר", "ראשון", "אסור", "לזרים"]) ∧
    (forbiddenToNonPriest true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 56).take 7 = ["בו", "ולא", "במעשר", "עליו", "ולא", "על", "מעשר"]) ∧
    (deathAndFifth false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.FirstTitheLikeTeruma
