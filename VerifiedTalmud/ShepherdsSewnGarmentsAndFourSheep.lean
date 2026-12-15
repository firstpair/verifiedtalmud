import VerifiedTalmud.Catalog
/-! 118b:16–17. The flags mark buying from a shepherd and buying a sewn garment. Goats, kids and fleeces may be stolen from the owner; sewn garments are presumed to be the shepherd’s own. The number is the count of sheep in one purchase. Four or five may be bought, since a shepherd would not steal so many at once; two may not. Counts of three are not stated and are left to the threshold of four. -/
namespace Talmud.ShepherdsSewnGarmentsAndFourSheep
open Catalog

def paragraph16 : List String := ["גמ׳", "ת\"ר", "אין", "לוקחין", "מן", "הרועים", "לא", "עזים", "ולא", "גדיים", "ולא", "גיזין", "ולא", "תלושין", "של", "צמר", "אבל", "לוקחין", "מהן", "תפורין", "מפני", "שהן", "שלהן", "ולוקחין", "מהן", "חלב", "וגבינה", "במדבר", "ולא", "בישוב"]
def paragraph17 : List String := ["ולוקחין", "מהן", "ד'", "וה'", "צאן", "ד'", "וה'", "גיזין", "אבל", "לא", "שתי", "צאן", "ולא", "שתי", "גיזין"]

def words : List String := paragraph16 ++ paragraph17
abbrev mayBuyFromShepherd (fromShepherd sewn : Bool) := !fromShepherd || sewn
abbrev mayBuyFlock (n : Nat) : Bool := decide (4 ≤ n)

theorem textualCase (s : Bool) :
    ((words.drop 16).take 7 = ["אבל", "לוקחין", "מהן", "תפורין", "מפני", "שהן", "שלהן"]) ∧
    (mayBuyFromShepherd true true = true ∧ mayBuyFromShepherd true false = false ∧ mayBuyFromShepherd false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Nat) :
    ((words.drop 30).take 5 = ["ולוקחין", "מהן", "ד'", "וה'", "צאן"]) ∧
    (mayBuyFlock (n + 4) = true ∧ mayBuyFlock 2 = false) := by
  refine ⟨by decide, ?_⟩
  simp [mayBuyFlock] <;> omega

end Talmud.ShepherdsSewnGarmentsAndFourSheep
