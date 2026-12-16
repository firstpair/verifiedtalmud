import VerifiedTalmud.Catalog
/-! 28a:8. A blemish appearing before the boundary can still have a thirty-day interval crossing it. This illustrates the ambiguity without deciding how the allowance is granted. The alternatives distinguish onset after and before the end of the first year. Equality is outside these strict alternatives. -/
namespace Talmud.ThirtyDaysAndTheFirstYearBoundary
open Catalog

def words : List String := ["ועדיין", "תיבעי", "לי", "שלשים", "יום", "אחר", "שנתו", "או", "דלמא", "קודם", "שנתו"]

abbrev readings124 (onset boundary : Nat) := (boundary < onset,onset < boundary)

theorem textualCase (b : Nat) :
    ((words.drop 0).take 7 = ["ועדיין", "תיבעי", "לי", "שלשים", "יום", "אחר", "שנתו"]) ∧
    (b > 0 → b-1 < b ∧ b < (b-1)+30) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t b : Nat) :
    ((words.drop 7).take 4 = ["או", "דלמא", "קודם", "שנתו"]) ∧
    (¬ ((readings124 t b).1 ∧ (readings124 t b).2)) := by
  refine ⟨by decide, ?_⟩
  unfold readings124
  omega

end Talmud.ThirtyDaysAndTheFirstYearBoundary
