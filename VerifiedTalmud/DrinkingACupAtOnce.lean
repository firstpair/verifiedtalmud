import VerifiedTalmud.Catalog
/-! 86b:10. The flags mark a small cup, sweet wine and a wide belly; without them one who drains his cup at once is a glutton. The rule does not apply when all three hold. -/
namespace Talmud.DrinkingACupAtOnce
open Catalog

def words : List String := ["ר'", "ישמעאל", "ברבי", "יוסי", "איקלע", "לבי", "רבי", "שמעון", "ברבי", "יוסי", "בן", "לקוניא", "יהבו", "ליה", "כסא", "קבליה", "בחד", "זימנא", "ושתייה", "בחד", "זימנא", "אמרי", "ליה", "לא", "סבר", "לה", "מר", "השותה", "כוסו", "בבת", "אחת", "הרי", "זה", "גרגרן", "אמר", "להו", "לא", "אמרי", "בכוסך", "קטן", "ויינך", "מתוק", "וכריסי", "רחבה"]

abbrev glutton (smallCup sweetWine wideBelly : Bool) : Bool := !(smallCup && sweetWine && wideBelly)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 1).take 3 = ["ישמעאל", "ברבי", "יוסי"]) else
  if p = «rabbi-shimon-b-r-yose-b-laqonya» then decide ((words.drop 7).take 5 = ["שמעון", "ברבי", "יוסי", "בן", "לקוניא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-shimon-b-r-yose-b-laqonya» = true ∧
     (words.drop 27).take 7 = ["השותה", "כוסו", "בבת", "אחת", "הרי", "זה", "גרגרן"]) ∧
    (glutton false false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-shimon-b-r-yose-b-laqonya» = true ∧
     (words.drop 38).take 6 = ["בכוסך", "קטן", "ויינך", "מתוק", "וכריסי", "רחבה"]) ∧
    (glutton true true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DrinkingACupAtOnce
