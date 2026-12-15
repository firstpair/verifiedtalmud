import VerifiedTalmud.Catalog
/-! 11b:2–3. Use frequency as a condition of coverage by this proposed court stipulation. The answer treats loss as uncommon. Exhibit two policies agreeing on the exceptional case and diverging on a common one. -/
namespace Talmud.RareLossAndTheCourtsStipulation
open Catalog

def paragraph2 : List String := ["ואמאי", "לימא", "לב", "בית", "דין", "מתנה", "עליהן"]
def paragraph3 : List String := ["אבודין", "קאמרת", "שאני", "אבודין", "דלא", "שכיחי"]

def words : List String := paragraph2 ++ paragraph3
abbrev available (policy common : Bool) := policy && common

theorem textualCase (p : Bool) :
    ((words.drop 1).take 6 = ["לימא", "לב", "בית", "דין", "מתנה", "עליהן"] ∧
     (words.drop 9).take 4 = ["שאני", "אבודין", "דלא", "שכיחי"]) ∧
    (available p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 7).take 6 = ["אבודין", "קאמרת", "שאני", "אבודין", "דלא", "שכיחי"]) ∧
    (available true false = available false false ∧ available true true ≠ available false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RareLossAndTheCourtsStipulation
