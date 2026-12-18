import VerifiedTalmud.Catalog
/-! 98a:4. In this inference each measure concerns either width or height. The explicit breadth attaches to the ledge and the different wording is taken to indicate distinct dimensions. Compare the inference with a reading that requires only the express breadth. The extra condition excludes measuring both widths. -/
namespace Talmud.TheBreadthWordAndTheTwoAltarDimensions
open Catalog

def words : List String := ["דיקא", "נמי", "דכתיב", "חיק", "האמה", "ואמה", "רוחב", "שמע", "מינה"]

abbrev reading1527 (baseWidth ledgeWidth : Bool) := ledgeWidth && (baseWidth != ledgeWidth)

theorem textualCase (b l : Bool) :
    ((words.drop 3).take 4 = ["חיק", "האמה", "ואמה", "רוחב"]) ∧
    (reading1527 b l = true ↔ b = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases l <;> decide

theorem consequence (b l : Bool) :
    ((words.drop 0).take 9 = ["דיקא", "נמי", "דכתיב", "חיק", "האמה", "ואמה", "רוחב", "שמע", "מינה"]) ∧
    (reading1527 b l ≠ l ↔ b = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases l <;> decide

end Talmud.TheBreadthWordAndTheTwoAltarDimensions
