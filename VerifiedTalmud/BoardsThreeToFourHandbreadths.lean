import VerifiedTalmud.Catalog
/-! 16a:7–8. Gap and width are in handbreadths; the flag marks Rav Pappa’s reading. The gap may not equal the board, which refutes Rav Pappa, who permits it. The Gemara credits the opposing view to Rav Huna son of Rav Yehoshua, who is listed among the people though the quoted words name Rav Pappa. “Its full width” means a gap the board enters and leaves easily, i.e. wider than the board. -/
namespace Talmud.BoardsThreeToFourHandbreadths
open Catalog

def paragraph7 : List String := ["קתני", "מיהת", "רישא", "מג'", "ועד", "ד'", "ובלבד", "שלא", "יהא", "בין", "זה", "לזה", "כמלואו", "תיובתא", "דרב", "פפא"]
def paragraph8 : List String := ["אמר", "לך", "רב", "פפא", "מאי", "מלואו", "נכנס", "ויוצא"]

def words : List String := paragraph7 ++ paragraph8
abbrev valid (gap boardWidth : Nat) (pappaView : Bool) : Bool := if pappaView then decide (gap ≤ boardWidth) else decide (gap < boardWidth)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 13).take 3 = ["תיובתא", "דרב", "פפא"]) else
  if p = «rav-pappa» then decide ((words.drop 16).take 4 = ["אמר", "לך", "רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 13 = ["קתני", "מיהת", "רישא", "מג'", "ועד", "ד'", "ובלבד", "שלא", "יהא", "בין", "זה", "לזה", "כמלואו"]) ∧
    (valid 3 3 false = false ∧ valid 2 3 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 20).take 4 = ["מאי", "מלואו", "נכנס", "ויוצא"]) ∧
    (valid 3 3 true = true ∧ valid 4 3 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoardsThreeToFourHandbreadths
