import VerifiedTalmud.Catalog
/-! 94b:15. Assume a common integral price per vine for the thousand vines in Isaiah’s image. The total valuation alone does not require actual uniform prices. The exposition contrasts potential value with briars under neglect in the generation devoted to study. Model the forgone full value under a simplifying zero-realization assumption. -/
namespace Talmud.IsaiahsVineyardAndItsUnrealizedValue
open Catalog

def words : List String := ["ועל", "אותו", "הדור", "הוא", "אומר", "(ישעיהו", "ז,", "כא)", "והיה", "ביום", "ההוא", "יחיה", "איש", "עגלת", "בקר", "ושתי", "צאן", "וגו'", "ואומר", "(ישעיהו", "ז,", "כג)", "והיה", "ביום", "ההוא", "יהיה", "כל", "מקום", "אשר", "יהיה", "שם", "אלף", "גפן", "באלף", "כסף", "לשמיר", "ולשית", "יהיה", "אע\"פ", "שאלף", "גפן", "באלף", "כסף", "לשמיר", "ולשית", "יהיה"]

abbrev worth1540 (unitPrice : Nat) := 1000 * unitPrice
abbrev realized1540 (tended : Bool) (value : Nat) := if tended then value else 0

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 5).take 3 = ["(ישעיהו", "ז,", "כא)"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «isaiah» = true ∧
     (words.drop 31).take 4 = ["אלף", "גפן", "באלף", "כסף"]) ∧
    (worth1540 p = 1000 ↔ p = 1) := by
  refine ⟨by decide, ?_⟩
  unfold worth1540; omega

theorem consequence (p : Nat) :
    (inPassage «isaiah» = true ∧
     (words.drop 38).take 8 = ["אע\"פ", "שאלף", "גפן", "באלף", "כסף", "לשמיר", "ולשית", "יהיה"]) ∧
    (0 < p → realized1540 false (worth1540 p) < realized1540 true (worth1540 p)) := by
  refine ⟨by decide, ?_⟩
  simp [realized1540, worth1540] <;> omega

end Talmud.IsaiahsVineyardAndItsUnrealizedValue
