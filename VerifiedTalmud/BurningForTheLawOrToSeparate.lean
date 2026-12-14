import VerifiedTalmud.Catalog
/-! 35b:6–7. To make kindling a simple prohibition. The counts are illustrative: kindling brings no sin offering of its own. To separate: each labor brings its own offering, so kindling counts as one more. -/
namespace Talmud.BurningForTheLawOrToSeparate
open Catalog

def paragraph6 : List String := ["אמר", "רבא", "כבר", "פסקה", "תנא", "דבי", "ר'", "ישמעאל", "דתנא", "דבי", "רבי", "ישמעאל", "(שמות", "לה,", "ג)", "לא", "תבערו", "אש", "מה", "ת\"ל"]
def paragraph7 : List String := ["מה", "ת\"ל", "אי", "לר'", "יוסי", "ללאו", "יצאת", "אי", "לרבי", "נתן", "לחלק", "יצאת", "כדתניא", "הבערה", "ללאו", "יצאת", "דברי", "ר'", "יוסי", "ר'", "נתן", "אומר", "לחלק", "יצאת"]

def words : List String := paragraph6 ++ paragraph7
abbrev sinOfferings (burnings otherLabors : Nat) (natanView : Bool) : Nat := if natanView then burnings + otherLabors else otherLabors

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "כבר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 22).take 3 = ["אי", "לר'", "יוסי"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 28).take 3 = ["לרבי", "נתן", "לחלק"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 33).take 6 = ["הבערה", "ללאו", "יצאת", "דברי", "ר'", "יוסי"]) ∧
    (sinOfferings 1 2 false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 39).take 5 = ["ר'", "נתן", "אומר", "לחלק", "יצאת"]) ∧
    (sinOfferings 1 2 true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurningForTheLawOrToSeparate
