import VerifiedTalmud.Catalog
/-! 12a:7–9. The number counts whole cycles. Counting both ends, one cycle gives eight years and two cycles fifteen, so the Jubilee could not fall fourteen years after a destruction in a first year. The flag says the year of destruction itself is not counted. Ravina reads “the fourteenth year after the year the city was smitten”, so the fifteen inclusive years become fourteen. Plain Ravina is entered as ravina-(i), the catalog’s entry for him. -/
namespace Talmud.FourteenYearsAfterTheCityWasSmitten
open Catalog

def paragraph7 : List String := ["בראשונה", "במוצאי", "שביעית", "מי", "משכחת", "לה", "והכתיב", "(יחזקאל", "מ,", "א)", "בעשרים", "וחמש", "שנה", "לגלותנו", "בראש", "השנה", "בעשור", "לחדש", "בארבע", "עשרה", "שנה", "אחר", "אשר", "הוכתה", "העיר", "איזו", "היא", "שנה", "שראש", "השנה", "בעשור", "לחדש", "הוי", "אומר", "זה", "יובל"]
def paragraph8 : List String := ["ואי", "ס\"ד", "בחד", "בשבוע", "חרוב", "מחד", "בשבוע", "לחד", "בשבוע", "תמני", "לחד", "בשבוע", "אחרינא", "חמש", "עשרה", "הוויין"]
def paragraph9 : List String := ["אמר", "רבינא", "בארבע", "עשרה", "שנה", "אחר", "שנה", "שהוכתה", "העיר"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev inclusiveSpan (cycles : Nat) : Nat := 7 * cycles + 1
abbrev counted (excludeFirst : Bool) (span : Nat) : Nat := if excludeFirst then span - 1 else span

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 52).take 2 = ["אמר", "רבינא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 45).take 7 = ["תמני", "לחד", "בשבוע", "אחרינא", "חמש", "עשרה", "הוויין"]) ∧
    (inclusiveSpan 1 = 8 ∧ inclusiveSpan 2 = 15) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 54).take 7 = ["בארבע", "עשרה", "שנה", "אחר", "שנה", "שהוכתה", "העיר"]) ∧
    (counted true (inclusiveSpan 2) = 14 ∧ counted false (inclusiveSpan 2) = 15) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourteenYearsAfterTheCityWasSmitten
