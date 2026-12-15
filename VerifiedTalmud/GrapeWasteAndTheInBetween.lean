import VerifiedTalmud.Catalog
/-! 34b:11–12. The flags mark resemblance to the fruit and to its waste. The detail names fruit, grapes, and fruit waste, vinegar; the generalization adds anything resembling either. The flags mark Ravina’s view and the in-between part of the grape. Rav Kahana includes male grapes and the skin; Ravina adds the in-between part. Plain Rav Kahana is left unnamed; plain Ravina is entered as ravina-(i), following the catalog convention. -/
namespace Talmud.GrapeWasteAndTheInBetween
open Catalog

def paragraph11 : List String := ["אמר", "מר", "מה", "הפרט", "מפורש", "פרי", "ופסולת", "פרי", "אף", "כל", "פרי", "ופסולת", "פרי", "פרי", "עינבי", "פסולת", "פרי", "מאי", "היא", "חומץ"]
def paragraph12 : List String := ["אף", "כל", "פרי", "מאי", "היא", "גוהרקי", "אף", "כל", "דפסולת", "פרי", "מאי", "היא", "אמר", "רב", "כהנא", "לאיתויי", "עינבי", "דכרין", "ועד", "זג", "אמר", "רבינא", "לאיתויי", "דבין", "הבינים"]

def words : List String := paragraph11 ++ paragraph12
abbrev resembles (fruitLike wasteLike : Bool) : Bool := fruitLike || wasteLike
abbrev included (ravinaView between : Bool) : Bool := !between || ravinaView

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 41).take 1 = ["רבינא"]) else
  false

theorem textualCase (w f : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 13).take 7 = ["פרי", "עינבי", "פסולת", "פרי", "מאי", "היא", "חומץ"]) ∧
    (resembles true w = true ∧ resembles f true = true ∧ resembles false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases f <;> decide

theorem consequence (b : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 40).take 5 = ["אמר", "רבינא", "לאיתויי", "דבין", "הבינים"]) ∧
    (included true b = true ∧ included false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.GrapeWasteAndTheInBetween
