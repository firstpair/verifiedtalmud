import VerifiedTalmud.Catalog
/-! 46a:15. The flag records whether the distinction applies; the number counts the authorities who disagree with the lenient one. The paragraph only poses the question to Rava, in the name of Rav Mesharshiya or of Rav Naḥman bar Yitzḥak. Against one opponent the lenient view prevails whether or not the distinction applies. -/
namespace Talmud.SingleAgainstManyInRabbinicLaw
open Catalog

def words : List String := ["אמר", "רב", "משרשיא", "לרבא", "ואמרי", "לה", "רב", "נחמן", "בר", "יצחק", "לרבא", "ובדרבנן", "לא", "שני", "בין", "יחיד", "במקום", "יחיד", "בין", "יחיד", "במקום", "רבים"]

abbrev lenientPrevails (distinction : Bool) (opponents : Nat) : Bool := !distinction || opponents ≤ 1

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 0).take 4 = ["אמר", "רב", "משרשיא", "לרבא"]) else
  if p = «rava» then decide ((words.drop 2).take 3 = ["משרשיא", "לרבא", "ואמרי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 6).take 5 = ["רב", "נחמן", "בר", "יצחק", "לרבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 18).take 4 = ["בין", "יחיד", "במקום", "רבים"]) ∧
    (lenientPrevails false 3 = true ∧ lenientPrevails true 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 11).take 7 = ["ובדרבנן", "לא", "שני", "בין", "יחיד", "במקום", "יחיד"]) ∧
    (lenientPrevails true 1 = true ∧ lenientPrevails false 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SingleAgainstManyInRabbinicLaw
