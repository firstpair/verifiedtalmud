import VerifiedTalmud.Catalog
/-! 58a:14. Not pierced. Estimate. -/
namespace Talmud.EstimateAcrossValley
open Catalog

def words : List String := ["אם", "היה", "גיא", "מעוקם", "מקדיר", "ועולה", "מקדיר", "ויורד", "הגיע", "לכותל", "אין", "אומרים", "יקוב", "הכותל", "אלא", "אומדו", "והולך", "לו"]

abbrev pierce5152 : Bool := false

theorem textualCase  :
    ((words.drop 8).take 6 = ["הגיע", "לכותל", "אין", "אומרים", "יקוב", "הכותל"]) ∧
    (pierce5152 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["אלא", "אומדו", "והולך", "לו"]) ∧
    (pierce5152 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EstimateAcrossValley
