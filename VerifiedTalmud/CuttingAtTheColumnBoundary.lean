import VerifiedTalmud.Catalog
/-! 14a:1. When the first book ends at the column bottom and the next starts at the top, no blank lines precede the new scroll. The explanation treats a leading blank as unsuitable. Every positive gap defeats this layout condition. -/
namespace Talmud.CuttingAtTheColumnBoundary
open Catalog

def words : List String := ["ואם", "בא", "לחתוך", "חותך", "מאי", "קאמר", "הכי", "קאמר", "שאם", "בא", "לחתוך", "חותך"]

abbrev leading527 (blank : Nat) := blank
abbrev possible527 (blank : Nat) := leading527 blank = 0

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואם", "בא", "לחתוך", "חותך"]) ∧
    (possible527 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 4).take 8 = ["מאי", "קאמר", "הכי", "קאמר", "שאם", "בא", "לחתוך", "חותך"]) ∧
    (¬ possible527 n ↔ 0 < n) := by
  refine ⟨by decide, ?_⟩
  unfold possible527 leading527
  omega

end Talmud.CuttingAtTheColumnBoundary
