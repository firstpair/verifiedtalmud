import VerifiedTalmud.Catalog
/-! 72a:9–11. The number counts years of use, the flag that he suppresses the mortgage deed. Three years of use would support his claim that he bought it, so he threatened to hide the deed. The first flag says the money is treated like a loan by document, the second that the property to be collected has been sold to others. Like a documented loan it is collected even from liened property; like an oral loan only from free property. Abaye compares it to Rabbi Asi’s ruling. -/
namespace Talmud.OrchardSoldThroughAMinorSon
open Catalog

def paragraph9 : List String := ["ההוא", "גברא", "דמשכין", "ליה", "פרדיסא", "לחבריה", "אכלה", "תלת", "שני", "א\"ל", "אי", "מזבנית", "לה", "ניהלי", "מוטב", "ואי", "לא", "כבישנא", "לה", "לשטר", "משכנתא", "ואמינא", "לקוחה", "היא", "בידי"]
def paragraph10 : List String := ["אזל", "קם", "אקנייה", "לבנו", "קטן", "והדר", "זבנה", "ניהליה"]
def paragraph11 : List String := ["זביני", "ודאי", "לא", "הוי", "זביני", "זוזי", "כמלוה", "בשטר", "דמו", "וגובה", "מנכסים", "משועבדים", "או", "דילמא", "כמלוה", "ע\"פ", "דמו", "ואינו", "גובה", "מנכסים", "משועבדים", "אמר", "אביי", "ולאו", "היינו", "דרבי", "אסי", "דאמר", "ר'", "אסי"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev claimHolds (years : Nat) (hidesDeed : Bool) : Bool := decide (years ≥ 3) && hidesDeed
abbrev collects (likeDocument liened : Bool) : Bool := !liened || likeDocument

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 54).take 2 = ["אמר", "אביי"]) else
  if p = «rabbi-assi» then decide ((words.drop 58).take 2 = ["דרבי", "אסי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 17).take 8 = ["כבישנא", "לה", "לשטר", "משכנתא", "ואמינא", "לקוחה", "היא", "בידי"]) ∧
    (claimHolds 3 true = true ∧ claimHolds 2 true = false ∧ claimHolds 3 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 38).take 7 = ["זוזי", "כמלוה", "בשטר", "דמו", "וגובה", "מנכסים", "משועבדים"]) ∧
    (collects d l = false ↔ d = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> decide

end Talmud.OrchardSoldThroughAMinorSon
