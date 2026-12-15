import VerifiedTalmud.Catalog
/-! 6a:23. The first coordinate indicates a saving for the offerer. Requiring the extras removes that saving. The second indicates adornment. In the comparison the two considerations conflict. The stated decision omits the additions to avoid adornment. -/
namespace Talmud.ShimonOnTheCostAndAdornment
open Catalog

def words : List String := ["לר\"ש", "איצטריך", "דתניא", "א\"ר", "שמעון", "בדין", "הוא", "שתהא", "מנחת", "חוטא", "טעונה", "שמן", "ולבונה", "שלא", "יהא", "חוטא", "נשכר", "ומפני", "מה", "אינה", "טעונה", "שלא", "יהא", "קרבנו", "מהודר", "ובדין", "הוא", "שתהא", "חטאת", "חלב", "טעונה", "נסכים"]

abbrev effects (extras : Bool) := (!extras,extras)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 2 = ["א\"ר", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 10 = ["שתהא", "מנחת", "חוטא", "טעונה", "שמן", "ולבונה", "שלא", "יהא", "חוטא", "נשכר"]) ∧
    ((effects true).1 = false ∧ (effects false).1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 8 = ["ומפני", "מה", "אינה", "טעונה", "שלא", "יהא", "קרבנו", "מהודר"]) ∧
    (effects e ≠ (false,false) ∧ (effects false).2 = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ShimonOnTheCostAndAdornment
