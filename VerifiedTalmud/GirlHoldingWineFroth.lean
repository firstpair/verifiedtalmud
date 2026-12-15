import VerifiedTalmud.Catalog
/-! 70b:1. The flags mark that the froth is presumed taken from the outside of the barrel and that a barrel was opened. Rava permits the wine, presuming she took the froth from outside. Explanation 0: she took it from the outside; explanation 1: she happened upon the last of it. Even with no froth left outside, Rava says she chanced upon it. -/
namespace Talmud.GirlHoldingWineFroth
open Catalog

def words : List String := ["ההיא", "רביתא", "דאישתכח", "דהות", "בי", "דני", "והות", "נקיטא", "אופיא", "בידה", "אמר", "רבא", "חמרא", "שרי", "אימר", "מגבה", "דחביתא", "שקלתיה", "ואע\"ג", "דליכא", "תו", "אימר", "אתרמויי", "איתרמי", "לה"]

abbrev winePermitted (presumedFromOutside barrelOpened : Bool) : Bool := presumedFromOutside || !barrelOpened
abbrev explanation (frothLeftOutside : Bool) : Nat := if frothLeftOutside then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 1 = ["רבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 4 = ["אמר", "רבא", "חמרא", "שרי"]) ∧
    (winePermitted true o = true ∧ winePermitted false false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 21).take 4 = ["אימר", "אתרמויי", "איתרמי", "לה"]) ∧
    (explanation false = 1 ∧ explanation true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GirlHoldingWineFroth
